# How to read these documents

Agents wrote these documents while working on Bald, usually in minutes and
with little review. They record what was measured, what was decided, and
which freedoms were granted. They are notes, not law.

- **A document is not a complete list.** It covers the cases someone looked
  at. When it says nothing about a case, nobody decided that case; it is not
  forbidden. Decide it from what the document is for.
- **Bald's goals come first.** Bald's output must behave correctly (programs
  run as they would with the reference linker) and be deterministic. Beyond
  that, prefer what is correct, simplest and fastest. If following a
  document's wording would make Bald worse at those, the wording is wrong.
- **A "decision" is a judgment made with what was known then.** It can
  change for a good reason. Argue from behaviour, evidence and cost. "A
  document says so", or "a test is skipped as a deliberate choice", is not a
  reason on its own.
- **Fix the document in the same change.** When the right change contradicts
  a document, or the document is out of date, change the document too, and
  say why in the commit message. Don't work around it, and don't stop to ask
  whether it may be changed.
- **The firm rules are few:** `AGENTS.md` (commit checks, no bulk output in
  Git), correct and deterministic output, and decisions the user made
  explicitly. Ask the user before reversing one of the user's own decisions.
  Everything else is open to judgment.
