import Portolan.UC.Impl
open UC.Impl

def N: Nat := 1

-- Does nothing
def idle : Machine Bool N := {
  State := Unit,
  state := (),
  step := fun (s : Unit) (_m : Message Bool N) => pure (s, none)
}

-- Flips and finishes execution
def env : Machine Bool N := {
  State := Bool,
  state := true,
  step := fun (s : Bool) (_m : Message Bool N) => do
    let b : Bool ← Prob.coin
    let fin : Message Bool N := { src := .env, dst := .env, kind := .final b, payload := false }
    pure (s, some fin)
}

def prot : Prot Bool N := { parties := fun _ => idle, func := idle }

#eval exec prot idle env 0
#eval exec prot idle env 1
#eval execT prot idle env 1

/- Output:

false                                              ← tape 0
true                                               ← tape 1
[{ src := env, dst := env, kind := initial, ... },  ← START_MESSAGE
 { src := env, dst := env, kind := final true, ... }]  ← Z's output

-/
