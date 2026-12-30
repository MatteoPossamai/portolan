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
in both worlds, and the same for 0. Exactly the same: this is Definition 2 of the paper.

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
| 2 | the probability of an answer is the sum over all the traces with that answer | `exec_sum` |
| 3 | for a run of a Z without coins, a Z that only replays its messages is just as good | `canonical_correct` |
| 4 | if some Z tells two worlds apart, a Z without coins does too | `deterministic_complete` |

The code also asks for three facts that are not in the paper's list of axioms:

| Fact | In plain words | Where it comes from |
| --- | --- | --- |
| `prExecT_nonneg` | a probability is never negative | obvious |
| `trace_finished` | a trace that can happen always contains the answer of Z | §3.2.1, text just before Axiom 2 |
| `canonical_deterministic` | the Z that replays messages uses no coins | how that Z is built |

Two differences from the paper:

| Topic | Paper | Here | Why |
| --- | --- | --- | --- |
| Answer of the Z that replays messages | always 1 (§3.2.1, text) | the answer written in the trace | a Z that always answers 1 cannot replay a trace that ends with 0 |
| Trace | messages between all machines (§2.1) | only the messages that Z sees | the Z that replays can only check what it sees |

## No step limit

The probabilities are those of the **full run**, however long it is. Lean cannot execute a run that
may never end, so `Impl.lean` gets there in two steps:

```shell
 exec k     a run cut after k messages. Can be executed: use it to try examples
 prExec     the limit when k grows. Used in the definition of security
```

With one fixed k, Z could waste messages until few are left, and tell two good worlds apart.

## Who may write to whom

| Who writes | To | Allowed? |
| --- | --- | --- |
| party | a party | no, only through F |
| Z | F | no, only through a party |
| F | Z | no, only through a party |
| anyone else | anyone else | yes |

A message that is not allowed counts as silence. The paper lists the channels of F only for its
example (§6.2.1, Listing 2), and gives no general rule: this one is our choice (`allowed` in
`Impl.lean`).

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

#eval Prob.Pr (exec 100 π silent Z) (fun b => b = some true)      -- 1/2
#eval (exec 100 π silent Z).sample (fun _ => true)                -- one run, all coins true: some true
```

100 is how many messages the run can use. `#eval` on `Pr` tries every coin result, so use it only with a few coins.

### Prove something

Every protocol realizes itself: the simulator S is the attacker A.

```lean
-- Use our machines as the meaning of UC (payload Bool, 1 party)
noncomputable instance : UC.Abstract.UCSemantics := createUCSemantics Bool 1

example (p : Prot Bool 1) : UC.Abstract.UCRealizes p p :=
  fun A => ⟨A, fun _ _ => rfl⟩
```

### A full proof

[Example2](../Example/Example2.lean): a one-time pad over an authenticated channel is as good as a
secure channel. It uses the ready-made machines in [Protocols/Gadgets.lean](../Protocols/Gadgets.lean).

## Limits today

- No party can be corrupted yet (`corruptedSet` is always `false`).
- The paper assumes that Z always answers. Here a run can also go on forever, or Z can stay silent:
  then there is no answer, and it counts neither as 0 nor as 1.

## Build

```shell
lake exe cache get      # only the first time: downloads Mathlib, already compiled (several GB)
lake build Portolan     # capital P
```
