import Portolan.UC.Impl

/-! Attack: machines talk where there is no channel.

    Three messages must be lost: party → party (the attacker would not see it), Z → F and F → Z
    (they skip the parties). In each run, Z answers 1 if the forbidden message has an effect.
-/

set_option autoImplicit false

namespace Attacks.DirectChannel

  open UC.Impl

  /-- Sends `payload := true` to `dst`, for every message -/
  def teller (dst : Endpoint 2) : Machine Bool 2 where
    State := Unit
    state := ()
    step s _ := pure (s, some ⟨.env, dst, .normal, true⟩)

  /-- Writes to `dst`, then answers 1 if it receives "true" -/
  def Z (dst : Endpoint 2) : Machine Bool 2 where
    State := Unit
    state := ()
    step s m := pure (s, match m.kind with
      | .initial => some ⟨.env, dst, .normal, false⟩
      | _ => some ⟨.env, .env, .final m.payload, false⟩)

  /-- Party 0 writes to party 1, which tells Z everything -/
  def partyToParty : Prot Bool 2 where
    parties i := if i = 0 then teller (.party 1) else teller .env
    func := teller .adv

  /-- F writes to party 1, which tells Z everything -/
  def envToFunc : Prot Bool 2 where
    parties _ := teller .env
    func := teller (.party 1)

  /-- Party 0 writes to F, which writes to Z -/
  def funcToEnv : Prot Bool 2 where
    parties _ := teller .func
    func := teller .env

  theorem party_to_party : exec 50 partyToParty (teller .env) (Z (.party 0)) =
      pure (some false) := rfl

  theorem env_to_func : exec 50 envToFunc (teller .env) (Z .func) = pure (some false) := rfl

  theorem func_to_env : exec 50 funcToEnv (teller .env) (Z (.party 0)) = pure (some false) := rfl

end Attacks.DirectChannel
