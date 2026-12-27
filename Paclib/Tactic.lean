import Paclib.Tactic.IR
import Paclib.Tactic.IR.FromExpr
import Paclib.Tactic.IR.ToSyntax
import Paclib.Tactic.IR.RoundTrip
import Paclib.Tactic.IR.NormalForm
import Paclib.Tactic.IR.Sexp
import Paclib.Tactic.Extract
import Paclib.Tactic.Compress
import Paclib.Tactic.TacticScripts
import Paclib.Tactic.Generalize
import Paclib.Tactic.Census
import Paclib.Tactic.Collapse
import Paclib.Tactic.Shape
import Paclib.Tactic.ProofAU
import Paclib.Tactic.HForm
import Paclib.Tactic.StepNames
import Paclib.Tactic.AU.Cross
import Paclib.Tactic.AU.Runs
import Paclib.Tactic.AU.Same
import Paclib.Tactic.AU.Stmts
import Paclib.Tactic.Gen
import Paclib.Tactic.Gen.Batch
import Paclib.Tactic.Gen.Search
import Paclib.Tactic.Naming
import Paclib.Tactic.Naming.Eval
import Paclib.Tactic.Review

/-! The tools of paclib, one file or folder per tool, as Mathlib keeps its tactics in `Mathlib/Tactic`. -/
