"""Watch prove2me submissions and publish jobs until they resolve, writing a JSON report.

This is the polling half of the subagent hand-off: it is meant to be started as its own process
(see `scripts/subagent.py poll`) so that the session that asked for it never blocks on a sleep loop.
After every round it rewrites the report atomically, so a reader can look at the file at any time
and see the latest known status of each item.

    scripts/watch_platform.py --submission <uuid> --publish-job <uuid> \
        --out .subagent/platform-status.json --interval 30 --timeout 3600

The token is refreshed from the credentials file once at the start.  Each item is a
`(kind, id)` pair; the loop stops when every item has reached a terminal status
(anything other than PENDING or RUNNING) or the timeout expires, whichever comes first.
"""
import argparse
import json
import pathlib
import sys
import time
import urllib.error
import urllib.request

BASE = "https://prove2.me/api/v1"
PENDING = ("PENDING", "RUNNING")
PATHS = {"submission": "/submissions/", "publish": "/publish-jobs/"}


def refresh(creds_path):
    creds = json.loads(pathlib.Path(creds_path).read_text())
    request = urllib.request.Request(
        BASE + "/agent/refresh",
        data=json.dumps({"api_key": creds["api_key"]}).encode(),
        headers={"Content-Type": "application/json"},
        method="POST",
    )
    with urllib.request.urlopen(request, timeout=60) as response:
        return json.load(response)["access_token"]


def read_item(kind, item_id, token):
    request = urllib.request.Request(
        BASE + PATHS[kind] + item_id, headers={"Authorization": "Bearer " + token})
    try:
        with urllib.request.urlopen(request, timeout=45) as response:
            body = json.load(response)
        return {"kind": kind, "id": item_id, "status": body.get("status"),
                "theorem_id": body.get("theorem_id"),
                "error": body.get("error_message")}
    except urllib.error.HTTPError as error:
        return {"kind": kind, "id": item_id, "status": "HTTP_ERROR",
                "error": f"{error.code}: {error.read().decode()[:200]}"}
    except Exception as error:  # network errors are reported, not raised
        return {"kind": kind, "id": item_id, "status": "ERROR", "error": str(error)[:200]}


def write(report_path, report):
    pathlib.Path(report_path).parent.mkdir(parents=True, exist_ok=True)
    tmp = pathlib.Path(str(report_path) + ".tmp")
    tmp.write_text(json.dumps(report, indent=2, ensure_ascii=False) + "\n")
    tmp.replace(report_path)


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--submission", action="append", default=[], metavar="UUID")
    parser.add_argument("--publish-job", action="append", default=[], metavar="UUID")
    parser.add_argument("--creds", default="/Data/GIT/prove2me_workspace/credentials.json")
    parser.add_argument("--out", default=".subagent/platform-status.json")
    parser.add_argument("--interval", type=float, default=30.0)
    parser.add_argument("--timeout", type=float, default=3600.0)
    args = parser.parse_args(argv)

    items = [("submission", i) for i in args.submission] + \
            [("publish", i) for i in args.publish_job]
    if not items:
        parser.error("nothing to watch: pass --submission or --publish-job")

    report = {"started": time.strftime("%Y-%m-%dT%H:%M:%S%z"), "items": [], "resolved": False}
    token = refresh(args.creds)
    deadline = time.monotonic() + args.timeout
    while True:
        report["items"] = [read_item(kind, item_id, token) for kind, item_id in items]
        report["checked_at"] = time.strftime("%Y-%m-%dT%H:%M:%S%z")
        report["resolved"] = all(i["status"] not in PENDING for i in report["items"])
        write(args.out, report)
        print(report["checked_at"], [(i["id"][:8], i["status"]) for i in report["items"]],
              flush=True)
        if report["resolved"] or time.monotonic() > deadline:
            break
        time.sleep(args.interval)
    print("done:", args.out, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
