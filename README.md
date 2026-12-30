# Portolan

Meta Framework for connecting different framework in various domains, including:

- Cryptography (example: Universal Composability)
- Programming Languages (example: Robust Compilation)
- ...and more to come...

All of the connections have solid academic bases. The aim of this project is to create a map of different frameworks in which a concept can be specified in, and derive more simply properties indirectly, travelling the network.

Named after the medieval charts that mapped routes between harbours, Portolan maps the proofs between frameworks.

![Pixel-art nautical chart titled Portolan, with routes linking three lands: Cryptography, Languages and Categories](assets/portolan-banner.png)

## Structure

Idea: write a protocol in Lean, prove it secure in one framework, then move that result along
proven edges to other frameworks.

```shell
 node  = a definition                 e.g.  UCRealizes  π F
 edge  = a theorem between nodes      e.g.  UCRealizes π F → RCSecure
 path  = edges chained together       A → B → C
 new framework = new node + one edge to any existing node
                 → it inherits every path already proven
```

The results that we aim to model are based on the bleeding edge of research in these fields.

## The current **implemented** map

Only UC so far. No edge to another framework yet.

```mermaid
flowchart TD
  M["Machine model<br/>UC/Impl.lean"] -. "partial: has sorry" .-> A["UCAxioms<br/>axioms 2-4"]
  M --> S["UCSemantics<br/>UC/Abstract.lean"]
  A -- extends --> S
  S --> R["UCRealizes π F"]
```

Solid = done · dashed = unfinished

## The ideal map

```mermaid
flowchart TD
  subgraph PL["PL side"]
    RrHP
    RHP
    RTP
  end

  subgraph Crypto["Crypto side"]
    SIM["one simulator for all protocols"]
    UC
    CUC["computational UC<br/>(PRHC knobs)"]
    SUCs["statistical UC"]
    QUC["quantum UC"]
    RS["Reactive Simulatability"]
    IITM
    SUC
    GUC
    SH["shielded oracles"]
    AN["angel-based"]
    SA["stand-alone<br/>(secure composability)"]
    SYM["symbolic"]
    IND["indifferentiability"]
    MS["multi-stage games"]
  end

  RrHP -. "?" .- SIM
  RHP <==> UC
  UC <==> CUC
  CUC --- SUCs
  RHP --- RTP
  RTP -. "?" .- RS

  UC --> IITM
  SUC --> UC
  GUC --> UC
  SUCs --> QUC

  UC --> SH --> AN --> SA

  SYM -- "auth / key exchange" --> UC
  SYM -- "hashes" --x UC
  IND --x MS
```

| Line | Meaning |
| --- | --- |
| thick, two arrows | proven equivalence |
| arrow | proven one way |
| dashed `?` | conjectured |
| cross | proven failure |
| plain line | related |

## Resources

| Edge | Source |
| --- | --- |
| UC = RHP | [UC is RC](https://squera.github.io/pdf/uc-is-sc-j.pdf), Thm 3 (perfect UC only) |
| computational UC = CRHC | [Computationally bounded RC](https://squera.github.io/pdf/submission.pdf), Thm 2 |
| RTP ─?─ Reactive Simulatability | UC is RC, §8.2.1 (conjectured) |
| UC ──► IITM | [Rausch-Küsters-Chevalier, EC 2022](https://eprint.iacr.org/2022/224) |
| SUC ──► UC | [Canetti-Cohen-Lindell](https://eprint.iacr.org/2014/553) |
| GUC ──► UC | [Badertscher et al., TCC 2020](https://eprint.iacr.org/2020/1209) |
| angel-based ⊃ shielded ⊃ UC | [Prabhakaran-Sahai](https://eprint.iacr.org/2004/139), [Broadnax et al.](https://eprint.iacr.org/2016/1043) |
| symbolic ──► UC | [Canetti-Herzog](https://eprint.iacr.org/2004/334); fails for hashes: [BPW 2006](https://eprint.iacr.org/2006/068) |
| indifferentiability ✗ multi-stage | [Ristenpart-Shacham-Shrimpton](https://eprint.iacr.org/2011/339) |
| statistical UC ──► quantum UC | [Unruh](https://arxiv.org/abs/0910.2912) |

## Possible benefits (interpretation)

1. **Free transfer**: prove once in UC, get IITM, quantum UC, etc. along existing edges.
2. **Negative edges recorded**: the system also says what cannot travel (e.g. hashes in the
   symbolic model).
3. **Open edges to attack**: RTP ↔ Reactive Simulatability and RrHP ↔ uniform simulation are
   stated but unproven. Each could be a standalone result.
4. **Edges carry parameters**: scheduling and the meaning of "poly-time" change which edges hold
   ([Canetti et al. 2007](https://eprint.iacr.org/2007/102),
   [Hofheinz et al. 2009](https://eprint.iacr.org/2009/023)), so edge types in Lean must name them.
