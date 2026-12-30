# Protocols

Ready-made pieces to build a protocol, and the ideal version to compare it with.

New to UC? Read [UC](../UC/README.md) first.

| File | What it has |
| --- | --- |
| [Gadgets.lean](Gadgets.lean) | machines: ideal channels, network, shared key, dummy parties |
| [AEAD.lean](AEAD.lean) | what a secure cipher is |

All the channels here are for **two parties and one message**: party 0 sends, party 1 receives.

## Gadgets

```shell
 ideal world                             real world

 Z ─► dummy 0 ─► F_SC ─► dummy 1 ─► Z    Z ─► party 0 ─► F_RAW ─► party 1 ─► Z
                  ▲                                        ▲
                  ▼                                        ▼
               simulator                               attacker
```

Every party talks to one service only, called `func` in the code.

### Services

| Name | World | What it does | The attacker sees | The attacker can |
| --- | --- | --- | --- | --- |
| `F_SC` | ideal | secure channel | the length | delay, drop, cause an error |
| `F_AUTH` | ideal | authenticated channel | the message | delay, drop, cause an error |
| `F_RAW` | real | open network | the ciphertext | also change it, or invent one |
| `F_KEY` | real | gives both parties the same key | nothing | nothing |

`F_SC` and `F_AUTH` are the same machine, `channel`. Only what leaks is different:

```lean
def F_AUTH                := channel (fun m => .plain m)          -- leaks the message
def F_SC (len : M → Nat)  := channel (fun m => .size (len m))     -- leaks the length
```

### Helpers

| Name | What it does |
| --- | --- |
| `Packet` | what a message can carry: plain text, ciphertext, key, length, order, error |
| `send` | writes a normal message |
| `dummy` | a party that only passes messages between Z and the service |
| `ideal F` | the ideal world: dummy parties around F |
| `withKey F G` | two services in one: key requests go to F, the rest to G |

## AEAD

AEAD is authenticated encryption: it hides the message, and detects changes. The usual AEAD also
protects some extra data sent in clear ("associated data"). Ours does not have it.

**Secure** is a game. The attacker gets one of two boxes, and guesses which one:

| Button | Real box | Ideal box |
| --- | --- | --- |
| `enc m` | encrypts `m` | encrypts zeros, of the same length |
| `dec c` | decrypts `c` | gives `m` only if `c` came from this box, else an error |

Each button works once.

`S.Secure ε`: for every attacker, the probability of answering "1" changes by at most ε from one
box to the other.

| In the code | Meaning |
| --- | --- |
| `AEAD` | a cipher: key, encrypt, decrypt |
| `Attack` | an attacker, as a tree of its moves |
| `Box` | what the box remembers |
| `realGame`, `idealGame` | the attacker plays with one of the boxes |

## Sources

| In the code | Source |
| --- | --- |
| `F_AUTH` | [Canetti 2018](https://eccc.weizmann.ac.il/report/2001/016/revision/6/download), §6.2.1, Figure 11 (`F_auth`) |
| `F_SC` | same, §6.2.2, Figure 12 (`F_smt`) |
| AEAD game | [Rogaway-Shrimpton 2007](https://web.cs.ucdavis.edu/~rogaway/papers/keywrap.pdf), Definition 1 |
| `F_RAW`, `F_KEY` | our own |

The differences from each source are written next to the definition.

## How to use them

```lean
-- real: your two parties, with a shared key and an authenticated channel
def π_OTP : Prot P 2 where
  parties := fun i => match i with
    | 0 => sender
    | 1 => receiver
  func := withKey (F_KEY coin) F_AUTH

-- ideal: one line
ideal (F_SC len)
```

The full example, with the proof that the two are exactly the same:
[Example2](../Example/Example2.lean).

## Build

```shell
lake build Portolan     # capital P
```
