# Universal Composability (UC)

UC says when a protocol is secure: **nobody can tell the real protocol from an ideal one**.

```shell
 real world:   protocol π  +  attacker A   ─┐
                                            ├─ Z watches, and answers 0 or 1
 ideal world:  ideal F     +  simulator S  ─┘
```

| Name | Meaning |
| --- | --- |
| π | the real protocol |
| F | the ideal version, secure by definition |
| A | the attacker, in the real world |
| S | the simulator: the attacker's stand-in, in the ideal world |
| Z | the environment: gives inputs, sees outputs, tries to tell the worlds apart |

`UCRealizes π F`: for every A there is an S such that every Z answers 1 with the same probability
in both worlds, and the same for 0.

## Structure

```mermaid
flowchart TD
  C["Coins and probabilities<br/>Prob/Coin.lean"] --> S["UCSemantics<br/>Abstract.lean"]
  S --> R["UCRealizes π F<br/>Abstract.lean"]
  S --> A["UCAxioms: axioms 2-4<br/>Abstract.lean"]
  S --> M["Machines that send messages<br/>Impl.lean"]
  A --> P["Proofs of axioms 2-4<br/>Impl.lean"]
  M --> P
```

| File | What it has |
| --- | --- |
| [Prob/Coin.lean](../Prob/Coin.lean) | `coin`, random runs (`Rand`), exact probabilities (`Pr`) |
| [Abstract.lean](Abstract.lean) | **what** UC is: definitions and axioms, no machines |
| [Impl.lean](Impl.lean) | **how** it runs: machines, messages, and the proofs of the axioms |

## The axioms

They come from [UC is RC](https://squera.github.io/pdf/uc-is-sc-j.pdf), §3.2.1. All three are proved
in `Impl.lean`. Axiom 1 is not stated yet.

| Axiom | In plain words | Proof |
| --- | --- | --- |
| 2 | the last message Z sends contains its answer | `exec_beta` |
| 3 | for a run of a Z without coins, a Z that only replays its messages is just as good | `canonical_correct` |
| 4 | if some Z tells two worlds apart, a Z without coins does too | `deterministic_complete` |

The code also asks for one fact that the paper does not list: the Z that replays messages uses no
coins (`canonical_deterministic`). So axiom 3 can be used on that Z too.

Axiom 3 has one condition that the paper does not write: the run must finish, so Z gave its answer
(`β m ≠ none`). Without it the axiom is false here: a run can also end with `none` because it was cut
off, and that says nothing about which messages Z saw.

## Examples

Both examples start with:

```lean
import Portolan.UC.Impl
open UC.Impl
```

### Run a protocol

A machine has a state and a `step`: it receives a message, and may send one.
Here the party answers with a coin, and Z outputs what it receives.

```lean
-- Never says anything
def silent : Machine Bool 1 where
  State := Unit
  state := ()
  step s _ := pure (s, none)

-- Answers every message with a coin
def party : Machine Bool 1 where
  State := Unit
  state := ()
  step s _ := do
    let c ← Prob.coin
    pure (s, some { src := .party 0, dst := .env, kind := .normal, payload := c })

-- Asks the party, then outputs the bit it gets back
def Z : Machine Bool 1 where
  State := Unit
  state := ()
  step s m := match m.kind with
    | .initial => pure (s, some { src := .env, dst := .party 0, kind := .normal, payload := false })
    | _ => pure (s, some { src := .env, dst := .env, kind := .final m.payload, payload := false })

def π : Prot Bool 1 := { parties := fun _ => party, func := silent }

#eval Prob.Pr (exec π silent Z) (fun b => b = some true)      -- 1/2
#eval (exec π silent Z).sample (fun _ => true)                -- one run, all coins true: some true
```

`#eval` on `Pr` tries every coin result, so use it only with a few coins.

### Prove something

Every protocol realizes itself: the simulator S is the attacker A.

```lean
-- Use our machines as the meaning of UC (payload Bool, 1 party)
instance : UC.Abstract.UCSemantics := createUCSemantics Bool 1

example (p : Prot Bool 1) : UC.Abstract.UCRealizes p p :=
  fun A => ⟨A, fun _ _ => rfl⟩
```

### A full proof

[Example2](../Example/Example2.lean): encryption over an open network is as good as a secure
channel. It uses the ready-made machines in [Protocols/Gadgets.lean](../Protocols/Gadgets.lean).

## Limits today

- No party can be corrupted yet (`corruptedSet` is always `false`).
- A run stops after `maxIter` messages. If Z has not answered by then, the result is `none`.

## Build

```shell
lake build Portolan     # capital P
```
