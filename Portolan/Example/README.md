# Examples

Start from the first one. Each file can be read from top to bottom.

New to UC (Universal Composability: "nobody can tell the real protocol from an ideal one")?
Read [UC](../UC/README.md) first.

| Example | What it shows | Framework | Proof? |
| --- | --- | --- | --- |
| [Example1](Example1.lean) | the basics: write a machine, run it, read an exact probability | UC | no, only runs |
| [Example2](Example2.lean) | a full security proof: a one-time pad gives a secure channel | perfect UC only | yes, `otp_realizes_sc` |

Perfect means that the two worlds are exactly the same for Z, with no small error allowed.

## Example1: the basics

One party that says nothing, and an environment Z that answers with a coin. Learn here:
`Machine`, `Prot`, `exec` (run it) and `Pr` (exact probability).

## Example2: a proof inside UC

To hide one bit `m`, send `c = m xor k`. The key `k` is a secret coin.

```shell
 real world    Z ─m─► sender ─c─► F_AUTH ─c─► receiver ─m─► Z     the attacker sees c
 ideal world   Z ─m─► dummy  ─m─► F_SC   ─m─► dummy    ─m─► Z     it sees only "1 bit"
```

Why it is secure: `m xor coin` is a coin too, so `c` says nothing about `m`.

To prove your own protocol, follow the same parts:

| Part | Question it answers | In the file |
| --- | --- | --- |
| 1. Protocol | what do the parties do? | `sender`, `receiver`, `π_OTP` |
| 2. Simulator | how to fake what the attacker sees? | `simulator` |
| 3. Try it | do both worlds give the same numbers? | `compare` |
| 4. One step | what does a single message do? | `hop`, `env_le` |
| 5. The coin | why is the fake perfect? | `xor_coin` |
| 6. Same run | do both worlds match, move by move? | `Moment`, `move` |
| 7. Result | the theorem | `otp_realizes_sc` |

First time here? Read 1, 2, 3, 5 and 7. Parts 4 and 6 only follow messages around.

Limits: one bit, one message, nobody is corrupted, and the shared key is given.

## Add an example

1. Create `ExampleN.lean` here, with everything inside `namespace ExampleN`.
2. Import it in [Portolan.lean](../../Portolan.lean). Without this, `lake build` does not check it.
3. Add a row to the table above.
