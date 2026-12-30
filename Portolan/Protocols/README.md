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

AEAD is authenticated encryption: it hides the message, and detects changes.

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

## How to use them

```lean
-- real: your two parties, with a shared key and an open network
def π_AEAD (S : AEAD) : Prot (Pkt S) 2 where
  parties := fun i => match i with
    | 0 => sender S
    | 1 => receiver S
  func := withKey (F_KEY S.keyGen) F_RAW

-- ideal: one line
ideal (F_SC S.len)
```

The full example, with the proof that the two are the same up to ε:
[Example2](../Example/Example2.lean).

## Build

```shell
lake build Portolan     # capital P
```
