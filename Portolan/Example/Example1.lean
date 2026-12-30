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

-- One run, with the coins read from an endless stream
#eval (exec prot idle env).sample (fun _ => false)
#eval (exec prot idle env).sample (fun _ => true)
#eval (execT prot idle env).sample (fun _ => true)

-- Exact probability over all coins that Z answers true
#eval Prob.Pr (exec prot idle env) (fun b => b = some true)

/- Output:

some false                                         ← every coin is false
some true                                          ← every coin is true
[{ src := env, dst := env, kind := initial, ... },  ← START_MESSAGE
 { src := env, dst := env, kind := final true, ... }]  ← Z's output
(1 : Rat)/2                                        ← Z's answer is one fair coin

-/
