"""Run a task as a subagent, with a context bundle scoped to it.

A delegated task should not have to rediscover the repository.  This tool builds the bundle a
subagent needs -- the modules that matter, the declarations to read first, the gates, the
conventions and the traps -- from `docs/Repo-Api-Map.json`, then hands the directory to whatever
command is configured to consume it.

    scripts/subagent.py bundle --task "prove the Codazzi equation" --module PullbackCurvature
    scripts/subagent.py run    --task "..." --module PullbackCurvature --cmd "my-model {bundle}"
    scripts/subagent.py verify

`bundle` writes `.subagent/<slug>/task.md` and `.subagent/<slug>/context.json` and prints the
directory.  `run` does the same and then executes the command with `{bundle}` replaced by that
directory; the command comes from `--cmd` or from `SUBAGENT_CMD`, so the tool is independent of
which model or CLI is behind it.  `verify` runs the repository's gates and reports each exit status,
which is what a subagent's result must pass before it is accepted.

The map is regenerated if it is missing, so the bundle always reflects the tree it is built from.
No network access, no model calls: the tool is the hand-off, not the model.
"""
import argparse
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time

ROOT = pathlib.Path(__file__).resolve().parent.parent
MAP = ROOT / "docs" / "Repo-Api-Map.json"
BUNDLES = ROOT / ".subagent"


def load_map():
    if not MAP.exists():
        subprocess.run([sys.executable, str(ROOT / "scripts" / "build_repo_map.py")], check=True)
    return json.loads(MAP.read_text())


def slug_of(task, given):
    if given:
        return given
    digest = hashlib.sha1(task.encode()).hexdigest()[:8]
    words = re.sub(r"[^a-z0-9]+", "-", task.lower()).strip("-")[:40].strip("-")
    return f"{words}-{digest}" if words else digest


def select_modules(m, names, topic):
    modules = m["lean_library"]["modules"]
    if names:
        missing = [n for n in names if n not in modules]
        for n in missing:
            print(f"warning: no module named {n} in the map", file=sys.stderr)
        return {n: modules[n] for n in names if n in modules}
    if topic:
        chosen = {k: v for k, v in modules.items() if v.get("topic") == topic}
        if not chosen:
            print(f"warning: no module has topic {topic}", file=sys.stderr)
        return chosen
    return modules


def write_bundle(args):
    m = load_map()
    modules = select_modules(m, args.module, args.topic)
    out = BUNDLES / slug_of(args.task, args.slug)
    out.mkdir(parents=True, exist_ok=True)
    context = {
        "task": args.task,
        "repository": m["repository"],
        "quick_start": m["quick_start"],
        "dimension_conventions": m["dimension_conventions"],
        "gates": m["commands"],
        "conventions": m["conventions"],
        "traps": m["traps"],
        "modules": modules,
        "definitions": m["definitions"] if args.with_definitions else [],
        "theorems": m["theorems"] if args.with_theorems else [],
    }
    (out / "context.json").write_text(json.dumps(context, indent=2, ensure_ascii=False) + "\n")

    lines = [f"# Task\n\n{args.task}\n", "## Read first\n"]
    for name, mod in modules.items():
        start = ", ".join(f"`{n}`" for n in mod["read_first"]) or "the module doc"
        lines.append(f"- `{mod['path']}` -- {mod['purpose']}  (start with {start})")
    lines += [
        "\n## Before you finish\n",
        "- every gate in `context.json` must exit 0; report the ones you ran and the ones you did not",
        "- one commit for this task, and nothing else in it",
        "- a check you did not run is a limitation, not a pass",
        "\n## Traps\n",
    ]
    lines += [f"- **{t['trap']}**: {t['detail']} ({t['where']})" for t in m["traps"]]
    lines += ["\n## Where to look\n"]
    for key, value in m["reading_order"].items():
        lines.append(f"- {key}: {value}" if isinstance(value, str)
                     else f"- {key}: {', '.join(value)}")
    (out / "task.md").write_text("\n".join(lines) + "\n")
    return out


def cmd_bundle(args):
    out = write_bundle(args)
    print(out.relative_to(ROOT))
    return 0


def cmd_run(args):
    out = write_bundle(args)
    print(f"bundle: {out.relative_to(ROOT)}")
    command = args.cmd or os.environ.get("SUBAGENT_CMD")
    if not command:
        print("no subagent command: pass --cmd or set SUBAGENT_CMD "
              "(the bundle is ready and can be read by hand)")
        return 2
    full = command.replace("{bundle}", str(out))
    print(f"running: {full}")
    return subprocess.call(full, shell=True, cwd=ROOT)


def cmd_poll(args):
    watcher = ROOT / "scripts" / "watch_platform.py"
    log = BUNDLES / f"poll-{time.strftime('%Y%m%d-%H%M%S')}.log"
    log.parent.mkdir(parents=True, exist_ok=True)
    command = [sys.executable, str(watcher), "--out", args.out,
               "--interval", str(args.interval), "--timeout", str(args.timeout)]
    for item in args.submission:
        command += ["--submission", item]
    for item in args.publish_job:
        command += ["--publish-job", item]
    with open(log, "w") as handle:
        child = subprocess.Popen(command, cwd=ROOT, stdout=handle,
                                 stderr=subprocess.STDOUT, start_new_session=True)
    print(f"polling in pid {child.pid}; report {args.out}; log {log.relative_to(ROOT)}")
    print("read the report when you need it: this call does not wait, and nothing wakes the session")
    return 0


def cmd_verify(args):
    status = 0
    for name, spec in load_map()["commands"].items():
        result = subprocess.run(spec["run"], shell=True, cwd=ROOT,
                                capture_output=True, text=True)
        verdict = "PASS" if result.returncode == 0 else "FAIL"
        print(f"{verdict}  {name:12s} {spec['run']}")
        if result.returncode != 0:
            status = 1
            tail = (result.stdout + result.stderr).strip().splitlines()[-5:]
            for line in tail:
                print(f"      {line}")
    return status


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    sub = parser.add_subparsers(dest="command", required=True)

    def common(p):
        p.add_argument("--task", required=True, help="what the subagent has to do")
        p.add_argument("--module", action="append", metavar="NAME",
                       help="module to include (repeatable); default is every module in the map")
        p.add_argument("--topic", help="include every module with this topic instead of naming them")
        p.add_argument("--slug", help="bundle directory name (default: derived from the task)")
        p.add_argument("--with-definitions", action="store_true",
                       help="also embed the list of Definitions/ bundles")
        p.add_argument("--with-theorems", action="store_true",
                       help="also embed the list of Theorems/ mirrors")

    p_bundle = sub.add_parser("bundle", help="write the bundle only")
    common(p_bundle)
    p_bundle.set_defaults(func=cmd_bundle)

    p_run = sub.add_parser("run", help="write the bundle and hand it to a command")
    common(p_run)
    p_run.add_argument("--cmd", help="command to run, with {bundle} replaced by the directory")
    p_run.set_defaults(func=cmd_run)

    p_poll = sub.add_parser("poll", help="watch submissions and publish jobs in a detached process")
    p_poll.add_argument("--submission", action="append", default=[], metavar="UUID")
    p_poll.add_argument("--publish-job", action="append", default=[], metavar="UUID")
    p_poll.add_argument("--out", default=".subagent/platform-status.json")
    p_poll.add_argument("--interval", type=float, default=30.0)
    p_poll.add_argument("--timeout", type=float, default=3600.0)
    p_poll.set_defaults(func=cmd_poll)

    p_verify = sub.add_parser("verify", help="run the repository's gates")
    p_verify.set_defaults(func=cmd_verify)

    args = parser.parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
