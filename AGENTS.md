# Agent rules

These are standing rules for any agent working in this repository.

## No blocking polls

Never wait on an external service inside a command. Concretely:

- no `sleep` loops, `while`/`until` retry loops, or repeated `GET`s within a
  single tool call, and no long `timeout` spent waiting for a job to change
  state;
- at most one non-blocking status read per response, then report what it says;
- when the next step depends on a queued job, give the user the exact command
  that finishes it, or the ids it needs, instead of sitting on the queue.

The verifier and publisher queues take 20-30 minutes per item and nothing
notifies the agent, so a wait loop only burns the user's time.
