/-
    «Calculus_21».PolyCalc.AsymptoticSyntax
    Released under Apache 2.0 license as described in the file LICENSE.
    Authors: JokerXin
-/

import «Calculus_21».PolyCalc.AsymptoticExpr
import «Calculus_21».Prelude.RFunction

open Lean Elab Term Meta

namespace Calculus_21

declare_syntax_cat asymExpr (behavior := both)

syntax:max (name := asymNum) num : asymExpr
syntax:max (name := asymSci) scientific : asymExpr
syntax:max (name := asymIdent) ident : asymExpr
syntax:max (name := asymParen) "(" asymExpr ")" : asymExpr
syntax:max (name := asymSqrt) "√" asymExpr:max : asymExpr
syntax:max (name := asymAbs) atomic("|" noWs) asymExpr noWs "|" : asymExpr
syntax:max (name := asymO) &"o" "(" asymExpr ")" : asymExpr
-- a space is required between a function name and its argument
syntax:max (name := asymApp) ident ws asymExpr:max : asymExpr
syntax:75 (name := asymNeg) "-" asymExpr:75 : asymExpr
syntax:75 (name := asymPow) asymExpr:76 " ^ " asymExpr:75 : asymExpr
syntax:70 (name := asymMul) asymExpr:70 " * " asymExpr:71 : asymExpr
syntax:70 (name := asymDiv) asymExpr:70 " / " asymExpr:71 : asymExpr
syntax:65 (name := asymAdd) asymExpr:65 " + " asymExpr:66 : asymExpr
syntax:65 (name := asymSub) asymExpr:65 " - " asymExpr:66 : asymExpr

/-- `asym[a] x ↦ F` (or `asym[a] x => F`) is the asymptotic expression `F` in the variable
`x` at the limit position `a`. When `[a]` is omitted, the position is `0`. -/
syntax (name := asymExplicit) "asym" ("[" term "]")? ident (" ↦ " <|> " => ") asymExpr : term

structure AsymEnv where
  pos : Expr
  name : String

private def realTy : Expr := mkConst ``Real

private def realFunTy : MetaM Expr :=
  mkArrow realTy (mkConst ``Real')

private def mkAsym (env : AsymEnv) (ctor : Name) (args : Array Expr) : MetaM Expr :=
  mkAppOptM ctor (#[some env.pos, some (mkStrLit env.name)] ++ args.map some)

private def realFunBuiltins : List (String × Name) := [
  ("sin", ``Real'.sin), ("cos", ``Real'.cos), ("tan", ``Real'.tan),
  ("cot", ``Real'.cot), ("sec", ``Real'.sec), ("csc", ``Real'.csc),
  ("sinh", ``Real'.sinh), ("cosh", ``Real'.cosh), ("tanh", ``Real'.tanh),
  ("coth", ``Real'.coth), ("sech", ``Real'.sech), ("csch", ``Real'.csch),
  ("arcsin", ``Real'.arcsin), ("arccos", ``Real'.arccos), ("arctan", ``Real'.arctan),
  ("arccot", ``Real'.arccot), ("arcsec", ``Real'.arcsec), ("arccsc", ``Real'.arccsc),
  ("log", ``Real'.log), ("floor", ``Real'.floor), ("ceil", ``Real'.ceil)]

private inductive AsymHead where
  | fn (c : Name)
  | ctor (c : Name)

private def builtinHead? : String → Option AsymHead
  | "sqrt" => some (AsymHead.ctor ``AsymptoticExpr.sqrt)
  | "abs" => some (AsymHead.ctor ``AsymptoticExpr.abs)
  | name => (realFunBuiltins.lookup name).map AsymHead.fn

private def applyHead (env : AsymEnv) : AsymHead → Expr → MetaM Expr
  | .fn c, arg => mkAsym env ``AsymptoticExpr.rfun' #[mkConst c, arg]
  | .ctor c, arg => mkAsym env c #[arg]

private def elabIdentTerm (id : Syntax) : TermElabM Expr :=
  withoutErrToSorry do instantiateMVars (← elabTerm id none)

private def ensureRealValued (id : Syntax) (name : String) (e : Expr) : TermElabM Expr := do
  let ty ← whnfR (← inferType e)
  if ← isDefEq ty (mkConst ``Real') then
    throwErrorAt id "`{name}` has type ℝ', but an asymptotic expression needs ℝ \
      or an RFunction (ℝ → ℝ')"
  if ty.isForall then
    throwErrorAt id "`{name}` has type {ty}, but an asymptotic expression needs ℝ \
      or an RFunction (ℝ → ℝ')"
  ensureHasType (some realTy) e

private def elabBareIdent (env : AsymEnv) (id : Syntax) : TermElabM Expr := do
  let name := id.getId.eraseMacroScopes.toString
  let mustApply := m!"`{name}` must be applied to an argument, e.g. `{name} {env.name}`"
  if name == env.name then
    return ← mkAsym env ``AsymptoticExpr.var #[]
  if name == "o" then
    throwErrorAt id "`o` must be written as `o(...)`"
  if (builtinHead? name).isSome then
    throwErrorAt id mustApply
  let e ← elabIdentTerm id
  if ← isDefEq (← whnfR (← inferType e)) (← realFunTy) then
    throwErrorAt id mustApply
  mkAsym env ``AsymptoticExpr.num #[← ensureRealValued id name e]

private def elabAppIdent (env : AsymEnv) (id : Syntax) (arg : Expr) : TermElabM Expr := do
  let name := id.getId.eraseMacroScopes.toString
  if name == env.name then
    throwErrorAt id "variable `{name}` is not a function"
  if name == "o" then
    throwErrorAt id "`o` must be written as `o(...)`"
  if let some h := builtinHead? name then
    return ← applyHead env h arg
  let e ← elabIdentTerm id
  unless ← isDefEq (← whnfR (← inferType e)) (← realFunTy) do
    throwErrorAt id "`{name}` is not a function ℝ → ℝ'"
  mkAsym env ``AsymptoticExpr.rfun #[e, arg]

private partial def elabAsymExpr (env : AsymEnv) (stx : Syntax) : TermElabM Expr := do
  let k := stx.getKind
  if k == choiceKind then
    match stx.getArgs.find? (·.isOfKind ``asymO) with
    | some alt => elabAsymExpr env alt
    | none => throwErrorAt stx "ambiguous asymptotic expression"
  else if k == ``asymNum || k == ``asymSci then
    mkAsym env ``AsymptoticExpr.num #[← elabTermEnsuringType stx[0] realTy]
  else if k == ``asymIdent then
    elabBareIdent env stx[0]
  else if k == ``asymParen then
    elabAsymExpr env stx[1]
  else if k == ``asymSqrt then
    mkAsym env ``AsymptoticExpr.sqrt #[← elabAsymExpr env stx[1]]
  else if k == ``asymAbs then
    mkAsym env ``AsymptoticExpr.abs #[← elabAsymExpr env stx[1]]
  else if k == ``asymO then
    mkAsym env ``AsymptoticExpr.o #[← elabAsymExpr env stx[2]]
  else if k == ``asymApp then
    elabAppIdent env stx[0] (← elabAsymExpr env stx[1])
  else if k == ``asymNeg then
    mkAsym env ``AsymptoticExpr.neg #[← elabAsymExpr env stx[1]]
  else if k == ``asymPow then
    mkAsym env ``AsymptoticExpr.pow #[← elabAsymExpr env stx[0], ← elabAsymExpr env stx[2]]
  else if k == ``asymMul then
    mkAsym env ``AsymptoticExpr.mul #[← elabAsymExpr env stx[0], ← elabAsymExpr env stx[2]]
  else if k == ``asymDiv then
    mkAsym env ``AsymptoticExpr.div #[← elabAsymExpr env stx[0], ← elabAsymExpr env stx[2]]
  else if k == ``asymAdd then
    mkAsym env ``AsymptoticExpr.add #[← elabAsymExpr env stx[0], ← elabAsymExpr env stx[2]]
  else if k == ``asymSub then
    mkAsym env ``AsymptoticExpr.sub #[← elabAsymExpr env stx[0], ← elabAsymExpr env stx[2]]
  else
    throwErrorAt stx "unsupported asymptotic expression"

@[term_elab asymExplicit]
def elabAsymExplicit : TermElab := fun stx _ => withoutErrToSorry do
  let pos ← if stx[1].getNumArgs == 0 then
      elabTermEnsuringType (← `(0)) (mkConst ``LimitPosition)
    else
      elabTermEnsuringType stx[1][1] (mkConst ``LimitPosition)
  let name := stx[2].getId.eraseMacroScopes.toString
  elabAsymExpr { pos, name } stx[4]

end Calculus_21
