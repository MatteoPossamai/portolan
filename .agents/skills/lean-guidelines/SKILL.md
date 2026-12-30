---
name: lean-guidelines
description: Rules for writing or reviewing Lean code in this repository. Use before changing or reviewing any .lean file, and when a definition, axiom or theorem from a paper is modelled in Lean.
---

# The one idea

Lean checks that the **proof** is right. It does not check that the **statement** is what the paper says.
Most mistakes here are in definitions, so review those first.

## Modelling a paper

1. **Cite it.** Above each modelled item: paper, section, number. Example: `UC is RC, §3.2.1, Axiom 3`.
2. **Compare symbol by symbol.** Every quantifier, side condition and `=`. If the paper has a formal
   version (Isabelle, Rocq), compare with that too.
3. **Write down every difference** next to the definition: stronger, weaker or extra condition, and why.
   For an extra condition, show an example that fails without it.
4. **Attack each definition.** Try to prove both in Lean:
   - something that should be secure is not
   - something that should be insecure is secure
5. **Check what Z can see.** Z must see only what the paper lets it see. Ask of each new field or limit:
   can Z use it to tell the two worlds apart? (step counts, sender names, who went silent)
6. **Check who can write what.** Can a machine lie about its name, or reach a machine it has no channel to?
7. **Abstract and Impl must agree.** If a proof needs a fact that only `Impl.lean` knows, add it to the
   abstract layer or say it is missing.

## Lean style

| Topic | Rule |
| --- | --- |
| Arrows | `→`, not `->` |
| Defs, variables | `lowerCamelCase` (`maxIter`, `corruptedSet`) |
| Types, structures | `UpperCamelCase` |
| Theorems | `snake_case`, say what is proved |
| Exception | names taken from the paper keep its notation (`F_SC`, `π`, `Zₙ`) |
| Description of a definition or theorem | `/-- ... -/` above it, so editors show it on hover |
| Line length | at most 100 characters |
| Namespaces | nothing at top level, examples included |
| Names to avoid | names Lean already uses (`get`, `set`) |
| Repeated fields | build on the existing instance, do not copy them |
| Comments | plain words, say **why**. Remove them when they stop being true |

## Before saying "done"

- [ ] `lake build` passes. It must build the `Portolan` library (the proofs), not only the executable
- [ ] every library and example file is imported in `Portolan.lean`, or `lake build` does not check it
- [ ] a style-only change leaves the code the same: only names, comments and layout differ
- [ ] no `sorry`, no `native_decide`, no new `axiom`
- [ ] `#print axioms <main theorem>` lists only `propext`, `Classical.choice`, `Quot.sound`
- [ ] README snippets run and give the output they claim
- [ ] README lists every known limit and every difference from the paper
