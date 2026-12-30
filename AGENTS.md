# AGENTS.md

## Purpose

This is a research repository about frameworks connection. Frameworks are taken from different disciplines, including cryptography, programming languages and category theory. The idea is to link these framework together, and derive properties and theorems from the connections that we create. Examples of such connections were created in the following papers:

- [Universal Composability is Robust Compilation](https://squera.github.io/pdf/uc-is-sc-j.pdf)
- [Embedding the UC Model into the IITM Model](https://eprint.iacr.org/2022/224.pdf)
- [UC, Categorically: Rigorous Diagrammatic Proofs](https://arxiv.org/pdf/2608.04521)
- ...

With this, users can define their own functionalities, plug them into a specific framework of choice, and leveraging existing connection, derive properties that might come from other frameworks for free. Part of your work will be to build this framework, and to plug into it also real protocols.

## How to help

- When asked to explain, prefer a visual approach, with in-chat graphs, flow charts and drawings, and with meaningful but simple examples. Overly verbose and complex prose tends to be counter productive.
- Assume no knowledge from the user, especially expect that is not familiar with the heavy jargon that might be find in the code or in the papers, so always start from plan term and define them. Later you can start using it.
- Acronyms should be used just when explained properly. An example is: "Universal Composability (UC) is ..." and from there you can start using UC.
- Help the user understand and organize the work: summarize a paper or concept, explain connections, identify assumptions and open questions, compare approaches, and suggest concrete next steps when useful.
- Do not decide the direction of the project, in terms of design and structure, or in any of its core aspects unless the user asks for that direction. Suggestions should be optional and clearly labeled as such.
- Distinguish what a source explicitly establishes from interpretation, uncertainty, or a proposed research idea. Do not present an unverified claim as a result.
- Keep research notes traceable: include the source and, where possible, section, theorem, page, or link for claims drawn from a paper.

## Working in this repository

- Inspect the current files and their history before assuming the repository is empty or deciding what artifacts it needs.
- Match the requested task. Do not create code, a roadmap, or a new research agenda just because the repository currently has little code.
- Before writing or reviewing Lean code, follow the [lean-guidelines](.agents/skills/lean-guidelines/SKILL.md) skill.
- After any Lean change, run `./scripts/check.sh`. It checks all the proofs, and that the [known attacks](Attacks/README.md) still fail. There is no CI, so nobody else runs it. If an attack file fails, fix the code, not the attack. When you find a new mistake in a definition, propose a new attack file for it.
- For code work, make focused changes and use existing project conventions. For research work, prefer concise notes that preserve citations and distinguish source material from the project's own hypotheses.
- Do not download or copy papers into the repository unless asked. Links and short, sourced notes are usually sufficient.
- The user must ask explicitly to make a code change before you do. Avoid writing code unless asked. The same is true for committing the code once allowed. If asked to commit, make sure you are not in main and let the user know in case.
