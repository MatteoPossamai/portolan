import Portolan.UC.Impl

/-! The smallest run: nobody talks, and Z answers with a coin -/

set_option autoImplicit false

namespace Example1

open UC.Impl

def numParties : Nat := 1

/-- Does nothing -/
def idle : Machine Bool numParties where
  State := Unit
  state := ()
  step := fun (s : Unit) (_m : Message Bool numParties) => pure (s, none)

/-- Flips and finishes execution -/
def env : Machine Bool numParties where
  State := Bool
  state := true
  step := fun (s : Bool) (_m : Message Bool numParties) => do
    let b : Bool ← Prob.coin
    let fin : Message Bool numParties :=
      { src := .env, dst := .env, kind := .final b, payload := false }
    pure (s, some fin)

/-- One idle party, and an idle service -/
def prot : Prot Bool numParties := { parties := fun _ => idle, func := idle }

-- One run, with the coins read from an endless stream
#eval (exec 100 prot idle env).sample (fun _ => false)
#eval (exec 100 prot idle env).sample (fun _ => true)
#eval (execT 100 prot idle env).sample (fun _ => true)

-- Exact probability over all coins that Z answers true
#eval Prob.Pr (exec 100 prot idle env) (fun b => b = some true)

/- Output:

some false                                         ← every coin is false
some true                                          ← every coin is true
[{ src := env, dst := env, kind := initial, ... },  ← startMessage
 { src := env, dst := env, kind := final true, ... }]  ← Z's output
1 / 2                                              ← Z's answer is one fair coin

-/

end Example1
