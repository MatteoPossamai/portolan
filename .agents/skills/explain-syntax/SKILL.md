---
name: explain-syntax
description: Explains a piece of Lean syntax through small examples unrelated to the code the user is writing, so the user learns the syntax without being given the answer.
disable-model-invocation: true
---

# What to do

The user knows **what** they want to write, but not **how** to write it in Lean. Teach the syntax, not the solution.

- **Use an unrelated example.** Pick an everyday topic (books, pets, shopping lists), never the types, names or
  logic of the user's code. If the example can be pasted in with only the names changed, it is too close: change it.
- **One piece of syntax per example.** Keep it to about 10 lines, with every type written out.
- **Show what it does.** Add `#eval` lines with their real output.
- **Explain each symbol** in a small table: syntax on the left, plain words on the right.
- **Do not write the user's line.** End by saying which of their blanks the syntax is for, and let them write it.
- **Run every example** on a scratch file (`lake env lean <file>`) before showing it. Never edit the user's files.
- Short and simple. No jargon. If a term is unavoidable, define it in a few words.
