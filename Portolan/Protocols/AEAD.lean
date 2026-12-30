import Portolan.Prob.Coin

/-! Authenticated encryption (AEAD): hides the message, and detects changes.
    One key is used for one message.

    The game follows Rogaway and Shrimpton, "Deterministic Authenticated-Encryption" (2007),
    Definition 1: https://web.cs.ucdavis.edu/~rogaway/papers/keywrap.pdf
    Differences:
    - the ideal box encrypts zeros. There, it gives random bits
    - the ideal box opens its own ciphertext. There, the attacker may not ask for it
    - each button works once, and encryption can flip coins
    - no associated data (AD: extra data, sent in clear but protected from changes)
-/

set_option autoImplicit false

namespace Protocols

  open Prob

  /-- A cipher: how to make a key, encrypt and decrypt -/
  structure AEAD where
    Key : Type
    Msg : Type
    Cipher : Type
    [decCipher : DecidableEq Cipher]
    len : Msg → Nat
    zero : Nat → Msg                              -- a fixed message of the given length
    keyGen : Rand Key
    enc : Key → Msg → Rand Cipher
    dec : Key → Cipher → Option Msg               -- none: not a valid ciphertext

  attribute [instance] AEAD.decCipher

  /-! ## What "secure" means

    An attacker plays against one of two boxes, and guesses which one it is:

                    real box                 ideal box
      enc m         enc k m                  enc k (zeros of the same length)
      dec c         dec k c                  m if c is the ciphertext made by the box, else none

    Each button works once.
  -/

  /-- An attacker for the game, drawn as a tree of its moves -/
  inductive Attack (S : AEAD) where
    | guess (b : Bool)
    | flip (next : Bool → Attack S)
    | enc (m : S.Msg) (next : Option S.Cipher → Attack S)      -- none: button already used
    | dec (c : S.Cipher) (next : Option S.Msg → Attack S)      -- none: invalid, or already used

  /-- What the box remembers -/
  structure Box (S : AEAD) where
    made : Option (S.Msg × S.Cipher)              -- the encrypted message, and its ciphertext
    closed : Bool                                 -- `dec` already used

  /-- The box at the start: nothing encrypted, `dec` not used -/
  def Box.new (S : AEAD) : Box S := { made := none, closed := false }

  /-- The attacker plays with the real box, and k is its key. Gives the guess -/
  def realGame {S : AEAD} (k : S.Key) (box : Box S) : Attack S → Rand Bool
    | .guess b => pure b
    | .flip next => .flip (fun c => realGame k box (next c))
    | .enc m next =>
      match box.made with
      | some _ => realGame k box (next none)
      | none => do
        let c ← S.enc k m
        realGame k { box with made := some (m, c) } (next (some c))
    | .dec c next =>
      realGame k { box with closed := true } (next (if box.closed then none else S.dec k c))

  /-- The honest answer of `dec`: only the ciphertext made by the box is valid -/
  def Box.open {S : AEAD} (box : Box S) (c : S.Cipher) : Option S.Msg :=
    match box.closed, box.made with
    | false, some (m, c') => if c = c' then some m else none
    | _, _ => none

  /-- The attacker plays with the ideal box. Gives the guess -/
  def idealGame {S : AEAD} (box : Box S) : Attack S → Rand Bool
    | .guess b => pure b
    | .flip next => .flip (fun c => idealGame box (next c))
    | .enc m next =>
      match box.made with
      | some _ => idealGame box (next none)
      | none => do
        let k ← S.keyGen
        let c ← S.enc k (S.zero (S.len m))
        idealGame { box with made := some (m, c) } (next (some c))
    | .dec c next => idealGame { box with closed := true } (next (box.open c))

  /-- No attacker tells the boxes apart with probability more than ε -/
  def AEAD.Secure (S : AEAD) (ε : Rat) : Prop :=
    ∀ D : Attack S,
      Close ε (Pr (S.keyGen >>= fun k => realGame k (Box.new S) D) id)
        (Pr (idealGame (Box.new S) D) id)

end Protocols
