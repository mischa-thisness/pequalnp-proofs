-- Fixtures for the checker's own suite (tools/check-lean.test.mjs): one module per outcome, each naming its
-- statement, kind and expected verdict in its header. `lake build CheckerSuite` compiles every fixture that is
-- meant to compile; CheckerSuite/DoesNotCompile.lean is left out on purpose. Never a default target.
import CheckerSuite.Axiom
import CheckerSuite.Check
import CheckerSuite.EqLemma
import CheckerSuite.Helper
import CheckerSuite.NativeDecide
import CheckerSuite.Redeclares
import CheckerSuite.RedeclaresTheorem
import CheckerSuite.Reduce
import CheckerSuite.ReduceAbsurd
import CheckerSuite.ReduceAnonymous
import CheckerSuite.ReduceContradiction
import CheckerSuite.ReduceDependent
import CheckerSuite.ReduceExtra
import CheckerSuite.ReduceFakeMatcher
import CheckerSuite.ReduceFalse
import CheckerSuite.ReduceFive
import CheckerSuite.ReduceHypothesisAbsurd
import CheckerSuite.ReduceMatch
import CheckerSuite.ReduceMeta
import CheckerSuite.ReduceOne
import CheckerSuite.ReduceSelf
import CheckerSuite.ReduceString
import CheckerSuite.Refute
import CheckerSuite.SameTheorem
import CheckerSuite.StatementElab
import CheckerSuite.StatementTactic
import CheckerSuite.Sorry
import CheckerSuite.Universe
import CheckerSuite.WithHelper
import CheckerSuite.WrongName
import CheckerSuite.WrongStatement
