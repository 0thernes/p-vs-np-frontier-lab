module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander S. Donahue (Independent Researcher)

/-!
# Palomar Comparator Challenge Contract (`PalomarChallenge.lean`)

Self-contained zero-import statement-only challenge module for Palomar's isolated
canonical-challenge verifier (`lean -o PalomarChallenge.olean PalomarChallenge.lean`)
and `lake comparator --config comparator.json --paranoid`.

Contains ONLY the pure mathematical definitions from `PVsNP.Basic`, `PVsNP.OTM`,
`PVsNP.NaturalProofs`, `PVsNP.SheafPolymorphism`, `PVsNP.CircuitPhaseTransition`,
`PVsNP.CatalyticAlgebra`, and `Challenge` transitively referenced by the 15 target
theorem statements, verbatim under their exact original fully-qualified namespaces and names.

Every `sorry` below is intentional and matched against the completely sorry-free
`PalomarSolution.lean` (and `Solution.lean`) across all 6 independent Lean 4.35.0 kernels.
This module is deliberately excluded from `defaultTargets` so `lake build` and
`lake check --paranoid` never ingest a single `sorry`.
-/

namespace PVsNP

/-- All bitstrings of length `n`, in canonical lexicographic order. -/
@[expose] public def allBitstrings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let rest := allBitstrings n
    rest.map (false :: ·) ++ rest.map (true :: ·)

@[expose] public section

-- ============================================================================
-- OTM Model & Complexity Classes (`PVsNP.OTM`)
-- ============================================================================

/-- An oracle is an arbitrary Boolean predicate on binary strings. -/
abbrev Oracle := List Bool → Bool

/-- A decision problem (language) is a Boolean predicate on binary strings. -/
public abbrev Language := List Bool → Bool

/-- Explicit 4-symbol tape alphabet: blank, 0, 1, and pair separator `#`. -/
public inductive Sym where
  | blank
  | zero
  | one
  | sep
  deriving DecidableEq, Repr, BEq

/-- Symbol match pattern (finite syntactic sugar over `Sym`). -/
public inductive SymPat where
  | any
  | exact (s : Sym)
  deriving DecidableEq, Repr, BEq

def SymPat.matches : SymPat → Sym → Bool
  | .any, _ => true
  | .exact s, t => s == t

/-- Tape head movement direction. -/
public inductive Dir where
  | left
  | stay
  | right
  deriving DecidableEq, Repr, BEq

def moveHead (pos : Nat) : Dir → Nat
  | .left => pos - 1
  | .stay => pos
  | .right => pos + 1

/-- Transition action for a 4-tape Oracle Turing Machine. -/
public inductive Action where
  | haltAccept
  | haltReject
  | step (nextState : Nat) (inDir : Dir)
         (w1Write : Option Sym) (w1Dir : Dir)
         (w2Write : Option Sym) (w2Dir : Dir)
         (qWrite : Option Sym) (qDir : Dir)
  | query (yesState : Nat) (noState : Nat)
  deriving DecidableEq, Repr, BEq

/-- One transition rule in a finite OTM table. -/
public structure Rule where
  state : Nat
  inPat : SymPat
  w1Pat : SymPat
  w2Pat : SymPat
  qPat : SymPat
  act : Action
  deriving DecidableEq, Repr, BEq

/-- Explicit finite 4-tape Oracle Turing Machine (start state is 0). -/
public structure OTM where
  rules : List Rule
  deriving DecidableEq, Repr, BEq

/-- Write an optional symbol to a one-sided infinite tape `Nat → Sym`. -/
def writeOpt (tape : Nat → Sym) (pos : Nat) : Option Sym → (Nat → Sym)
  | none => tape
  | some s => fun i => if i == pos then s else tape i

/-- Read the binary query string from cells `0 .. qHead - 1` of the query tape. -/
def readQueryAux (tape : Nat → Sym) (k : Nat) : List Bool :=
  Nat.rec [] (fun n ih => ih ++ [tape n == Sym.one]) k

def readQuery (tape : Nat → Sym) (qHead : Nat) : List Bool :=
  readQueryAux tape qHead

/-- Full machine configuration of a 4-tape OTM. -/
public structure Config where
  state : Nat
  inTape : Nat → Sym
  inHead : Nat
  w1Tape : Nat → Sym
  w1Head : Nat
  w2Tape : Nat → Sym
  w2Head : Nat
  qTape : Nat → Sym
  qHead : Nat
  halted : Option Bool

def blankTape : Nat → Sym := fun _ => Sym.blank

def tapeOfList (xs : List Sym) : Nat → Sym :=
  fun i => xs.getD i Sym.blank

def initConfig (inp : List Sym) : Config :=
  { state := 0
    inTape := tapeOfList inp
    inHead := 0
    w1Tape := blankTape
    w1Head := 0
    w2Tape := blankTape
    w2Head := 0
    qTape := blankTape
    qHead := 0
    halted := none }

def findAction (rules : List Rule) (st : Nat) (sIn sW1 sW2 sQ : Sym) : Action :=
  match rules.find? (fun r =>
      r.state == st && r.inPat.matches sIn && r.w1Pat.matches sW1 &&
      r.w2Pat.matches sW2 && r.qPat.matches sQ) with
  | some r => r.act
  | none => Action.haltReject

/-- Single step with optional logged oracle query. -/
def stepLog (O : Oracle) (M : OTM) (cfg : Config) : Config × Option (List Bool) :=
  match cfg.halted with
  | some _ => (cfg, none)
  | none =>
    let sIn := cfg.inTape cfg.inHead
    let sW1 := cfg.w1Tape cfg.w1Head
    let sW2 := cfg.w2Tape cfg.w2Head
    let sQ  := cfg.qTape  cfg.qHead
    match findAction M.rules cfg.state sIn sW1 sW2 sQ with
    | .haltAccept => ({ cfg with halted := some true }, none)
    | .haltReject => ({ cfg with halted := some false }, none)
    | .step ns inD w1W w1D w2W w2D qW qD =>
      ({ cfg with
          state  := ns
          inHead := moveHead cfg.inHead inD
          w1Tape := writeOpt cfg.w1Tape cfg.w1Head w1W
          w1Head := moveHead cfg.w1Head w1D
          w2Tape := writeOpt cfg.w2Tape cfg.w2Head w2W
          w2Head := moveHead cfg.w2Head w2D
          qTape  := writeOpt cfg.qTape  cfg.qHead  qW
          qHead  := moveHead cfg.qHead  qD }, none)
    | .query yS nS =>
      let q := readQuery cfg.qTape cfg.qHead
      let ans := O q
      ({ cfg with
          state := if ans then yS else nS
          qTape := blankTape
          qHead := 0 }, some q)

/-- Multi-step execution returning final configuration and list of all oracle queries made. -/
def runLog (O : Oracle) (M : OTM) : Nat → Config → Config × List (List Bool)
  | 0, cfg => (cfg, [])
  | t + 1, cfg =>
    let (cfg1, oq) := stepLog O M cfg
    let (cfgF, qs) := runLog O M t cfg1
    match oq with
    | none => (cfgF, qs)
    | some q => (cfgF, q :: qs)

def run (O : Oracle) (M : OTM) (t : Nat) (cfg : Config) : Config :=
  (runLog O M t cfg).1

/-- Input encodings for decision machines (`x`) and verifiers (`x # w`). -/
def encodeBits (xs : List Bool) : List Sym :=
  xs.map (fun b => if b then Sym.one else Sym.zero)

def encodePair (x w : List Bool) : List Sym :=
  encodeBits x ++ [Sym.sep] ++ encodeBits w

/-- Polynomial time bound `(n + 1)^c + c`. -/
def polyBound (c n : Nat) : Nat :=
  (n + 1) ^ c + c

/-- `M` decides language `L` relative to oracle `O` within polynomial bound `polyBound c`. -/
def DecidesInPoly (O : Oracle) (M : OTM) (L : Language) (c : Nat) : Prop :=
  ∀ x : List Bool, (run O M (polyBound c x.length) (initConfig (encodeBits x))).halted = some (L x)

/-- Complexity class `P^O`: languages decided by a polynomial-time deterministic 4-tape OTM. -/
def InP (O : Oracle) (L : Language) : Prop :=
  ∃ M : OTM, ∃ c : Nat, DecidesInPoly O M L c

/-- Complexity class `NP^O`: languages verified by a polynomial-time deterministic 4-tape OTM
    taking `(x # w)` with witness length bounded by `polyBound d |x|`. -/
def InNP (O : Oracle) (L : Language) : Prop :=
  ∃ V : OTM, ∃ c d : Nat, ∀ x : List Bool,
    L x = true ↔
      ∃ w : List Bool, w.length ≤ polyBound d x.length ∧
        (run O V (polyBound c x.length) (initConfig (encodePair x w))).halted = some true

-- ============================================================================
-- Natural Proofs (`PVsNP.NaturalProofs`)
-- ============================================================================

/-- A combinatorial property of `n`-variable Boolean functions, given as a
    Boolean predicate on truth tables of length `2^n`. -/
abbrev CombProperty := List Bool → Bool

/-- Number of `n`-variable truth tables accepted by `C`. -/
def propCount (C : CombProperty) (n : Nat) : Nat :=
  ((allBitstrings (2 ^ n)).filter C).length

/-- Exact integer largeness: `Pr_{f ~ U_n}[C(f) = 1] ≥ numer / denom`. -/
def IsLarge (C : CombProperty) (n numer denom : Nat) : Prop :=
  0 < denom ∧ numer * 2 ^ (2 ^ n) ≤ denom * propCount C n

/-- Usefulness against a class `F` of `n`-variable truth tables: every truth
    table in `F` is rejected by `C`. -/
def IsUsefulAgainst (C : CombProperty) (n : Nat) (F : List Bool → Prop) : Prop :=
  ∀ tt : List Bool, tt.length = 2 ^ n → F tt → C tt = false

/-- A finite keyed pseudorandom function family mapping `k`-bit keys to
    `n`-variable Boolean truth tables of length `2^n`. -/
structure PRFFamily (n k : Nat) where
  eval : List Bool → List Bool
  eval_len : ∀ key : List Bool, key.length = k → (eval key).length = 2 ^ n

/-- Number of `k`-bit keys on which distinguisher `D` accepts the PRF output. -/
def prfCount {n k : Nat} (P : PRFFamily n k) (D : CombProperty) : Nat :=
  ((allBitstrings k).filter (fun key => D (P.eval key))).length

/-- Exact integer distinguishing advantage:
    `|Pr[D(U_n) = 1] - Pr[D(P_k) = 1]| ≥ numer / denom`. -/
def BreaksPRFWithAdv {n k : Nat} (P : PRFFamily n k) (D : CombProperty)
    (numer denom : Nat) : Prop :=
  0 < denom ∧
  numer * (2 ^ (2 ^ n) * 2 ^ k) ≤
    Int.natAbs ((propCount D n * 2 ^ k : Int) - (prfCount P D * 2 ^ (2 ^ n) : Int)) * denom

/-- A truth table is constant if all its entries are equal. -/
def IsConstantTT (tt : List Bool) : Prop :=
  ∃ b : Bool, tt = List.replicate tt.length b

/-- Explicit combinatorial property accepting all non-constant truth tables. -/
def nonConstantProp (tt : List Bool) : Bool :=
  tt.any (fun b => b != tt.headD false)

-- ============================================================================
-- Sheaf Contextuality & Polymorphism Rigidity (`PVsNP.SheafPolymorphism`)
-- ============================================================================

/-- A Boolean constraint on `n` variables. -/
abbrev BoolConstraint (n : Nat) := (Fin n → Bool) → Bool

/-- A constraint system admits a global section (satisfying assignment). -/
def HasGlobalSection {n : Nat} (cs : List (BoolConstraint n)) : Prop :=
  ∃ a : Fin n → Bool, ∀ c ∈ cs, c a = true

/-- Deleting constraint `idx` yields a locally satisfiable subsystem. -/
def SatisfiableWithout {n : Nat} (cs : List (BoolConstraint n)) (idx : Nat) : Prop :=
  ∃ a : Fin n → Bool, ∀ (j : Nat) (hj : j < cs.length), j ≠ idx → (cs[j]'hj) a = true

/-- Maximal (strong) sheaf contextuality: no global section exists, yet every
    drop-1 proper subsystem admits a local section. -/
def IsMaximallyContextual {n : Nat} (cs : List (BoolConstraint n)) : Prop :=
  ¬ HasGlobalSection cs ∧ ∀ idx < cs.length, SatisfiableWithout cs idx

/-- Odd-cycle XOR-2SAT system on `n = 2k + 1` variables. -/
def oddCycleConstraint (k : Nat) (i : Nat) : BoolConstraint (2 * k + 1) :=
  fun a =>
    let n := 2 * k + 1
    xor (a ⟨i % n, Nat.mod_lt i (Nat.zero_lt_succ (2 * k))⟩) (a ⟨(i + 1) % n, Nat.mod_lt (i + 1) (Nat.zero_lt_succ (2 * k))⟩)

def oddCycleSystem (k : Nat) : List (BoolConstraint (2 * k + 1)) :=
  (List.range (2 * k + 1)).map (oddCycleConstraint k)

/-- Explicit 9-variable, 6-equation Mermin–Peres `3×3` Magic Square in `XOR-3SAT`. -/
def xor3Constraint (i j l : Fin 9) (rhs : Bool) : BoolConstraint 9 :=
  fun a => (xor (xor (a i) (a j)) (a l)) == rhs

def merminPeresSystem : List (BoolConstraint 9) :=
  [ xor3Constraint ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ false
  , xor3Constraint ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ false
  , xor3Constraint ⟨6, by decide⟩ ⟨7, by decide⟩ ⟨8, by decide⟩ false
  , xor3Constraint ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨6, by decide⟩ false
  , xor3Constraint ⟨1, by decide⟩ ⟨4, by decide⟩ ⟨7, by decide⟩ false
  , xor3Constraint ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨8, by decide⟩ true ]

/-- Ternary Boolean relation `R ⊆ {0,1}^3` preserved by a `k`-ary operation `f`. -/
def Preserves3 (R : Bool → Bool → Bool → Prop) {k : Nat} (f : (Fin k → Bool) → Bool) : Prop :=
  ∀ x y z : Fin k → Bool,
    (∀ i : Fin k, R (x i) (y i) (z i)) → R (f x) (f y) (f z)

/-- Binary Boolean relation `R ⊆ {0,1}^2` preserved by a `k`-ary operation `f`. -/
def Preserves2 (R : Bool → Bool → Prop) {k : Nat} (f : (Fin k → Bool) → Bool) : Prop :=
  ∀ x y : Fin k → Bool,
    (∀ i : Fin k, R (x i) (y i)) → R (f x) (f y)

/-- All-positive 3-SAT clause `x ∨ y ∨ z` (forbids `(0,0,0)`). -/
def R000 (a b c : Bool) : Prop := a = true ∨ b = true ∨ c = true

/-- All-negative 3-SAT clause `¬x ∨ ¬y ∨ ¬z` (forbids `(1,1,1)`). -/
def R111 (a b c : Bool) : Prop := a = false ∨ b = false ∨ c = false

/-- 3-variable affine XOR relation `x ⊕ y ⊕ z = rhs`. -/
def RXor3 (rhs a b c : Bool) : Prop := xor (xor a b) c = rhs

/-- Horn 3-SAT clause `¬x ∨ ¬y ∨ z`. -/
def RHorn (a b c : Bool) : Prop := a = false ∨ b = false ∨ c = true

/-- Dual-Horn 3-SAT clause `x ∨ y ∨ ¬z`. -/
def RDualHorn (a b c : Bool) : Prop := a = true ∨ b = true ∨ c = false

/-- General 2-SAT clause `(a = p) ∨ (b = q)`. -/
def R2Clause (p q a b : Bool) : Prop := a = p ∨ b = q

/-- Ternary Mal'tsev (affine) operation `x ⊕ y ⊕ z`. -/
def opMaltsev (v : Fin 3 → Bool) : Bool :=
  xor (xor (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)) (v ⟨2, by decide⟩)

/-- Ternary Majority operation. -/
def opMajority (v : Fin 3 → Bool) : Bool :=
  (v ⟨0, by decide⟩ && v ⟨1, by decide⟩) ||
  (v ⟨1, by decide⟩ && v ⟨2, by decide⟩) ||
  (v ⟨0, by decide⟩ && v ⟨2, by decide⟩)

/-- Binary conjunction. -/
def opAnd (v : Fin 2 → Bool) : Bool :=
  v ⟨0, by decide⟩ && v ⟨1, by decide⟩

/-- Binary disjunction. -/
def opOr (v : Fin 2 → Bool) : Bool :=
  v ⟨0, by decide⟩ || v ⟨1, by decide⟩

/-- A `k`-ary Boolean operation is a projection (dictator). -/
def IsProjection {k : Nat} (f : (Fin k → Bool) → Bool) : Prop :=
  ∃ j : Fin k, ∀ v : Fin k → Bool, f v = v j

-- ============================================================================
-- Circuit Phase Transitions & Permanent/Determinant (`PVsNP.CircuitPhaseTransition`)
-- ============================================================================

/-- Elementary gate over the De Morgan basis `{const, and, or, not}`. -/
inductive GateOp where
  | const (b : Bool)
  | and (i j : Nat)
  | or (i j : Nat)
  | not (i : Nat)
  deriving Repr, DecidableEq

/-- Evaluate a single gate against the current wire values. -/
def evalGate (wires : List Bool) (g : GateOp) : Bool :=
  GateOp.casesOn g
    (fun b => b)
    (fun i j => wires.getD i false && wires.getD j false)
    (fun i j => wires.getD i false || wires.getD j false)
    (fun i => !(wires.getD i false))

/-- Evaluate a straight-line DAG circuit on input bitstring `x`, appending each
    gate's output wire in topological order. -/
def evalCircuit (x : List Bool) (gs : List GateOp) : List Bool :=
  gs.foldl (fun ws g => ws ++ [evalGate ws g]) x

/-- Number of NOT gates in a circuit. -/
def notCount : List GateOp → Nat
  | [] => 0
  | .not _ :: gs => 1 + notCount gs
  | _ :: gs => notCount gs

/-- A circuit with output wire map `outs : Fin n → Nat` inverts all `n` input bits. -/
def ComputesInverter (n : Nat) (gs : List GateOp) (outs : Fin n → Nat) : Prop :=
  ∀ x : List Bool, x.length = n →
    ∀ i : Fin n, (evalCircuit x gs).getD (outs i) false = !(x.getD i.val false)

/-- Elementary gate over the `{1, XOR, AND}` basis (`F_2` polynomials). -/
inductive XorAndOp where
  | const (b : Bool)
  | xor (i j : Nat)
  | and (i j : Nat)
  deriving Repr, DecidableEq

def evalXorAndGate (wires : List Bool) : XorAndOp → Bool
  | .const b => b
  | .xor i j => xor (wires.getD i false) (wires.getD j false)
  | .and i j => wires.getD i false && wires.getD j false

def evalXorAndCircuit (x : List Bool) (gs : List XorAndOp) : List Bool :=
  gs.foldl (fun ws g => ws ++ [evalXorAndGate ws g]) x

def andCount : List XorAndOp → Nat
  | [] => 0
  | .and _ _ :: gs => 1 + andCount gs
  | _ :: gs => andCount gs

/-- Evaluate an `F_2` polynomial given as a list of monomials (lists of variable indices). -/
def evalMonomial {n : Nat} (m : List (Fin n)) (x : Fin n → Bool) : Bool :=
  m.all (fun i => x i)

def evalPolyF2 {n : Nat} (ms : List (List (Fin n))) (x : Fin n → Bool) : Bool :=
  ms.foldl (fun acc m => xor acc (evalMonomial m x)) false

/-- `f : (Fin n → Bool) → Bool` has `F_2` algebraic degree `≤ d`. -/
def HasF2DegLe (n : Nat) (f : (Fin n → Bool) → Bool) (d : Nat) : Prop :=
  ∃ ms : List (List (Fin n)), (∀ m ∈ ms, m.length ≤ d) ∧ ∀ x, f x = evalPolyF2 ms x

/-- `n`-variable conjunction `AND_n(x) = x_0 ∧ ... ∧ x_{n-1}`. -/
def andN (n : Nat) (x : Fin n → Bool) : Bool :=
  (List.finRange n).all x

/-- Extract input bitstring from a `Fin n → Bool` vector. -/
def vecToBits {n : Nat} (x : Fin n → Bool) : List Bool :=
  (List.finRange n).map x

/-- Delete row `0` and column `c` from an `(n+1) × (n+1)` matrix. -/
def minor0 {n : Nat} (A : Fin (n + 1) → Fin (n + 1) → Int) (c : Fin (n + 1)) :
    Fin n → Fin n → Int :=
  fun i j =>
    let col : Fin (n + 1) :=
      if j.val < c.val then ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ else ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    A ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ col

/-- Exact integer Permanent via Laplace expansion along row 0. -/
def permInt : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, A =>
    (List.finRange (n + 1)).foldl
      (fun acc c => acc + A ⟨0, Nat.zero_lt_succ n⟩ c * permInt n (minor0 A c)) 0

/-- Exact integer Determinant via Laplace expansion along row 0. -/
def detInt : (n : Nat) → (Fin n → Fin n → Int) → Int
  | 0, _ => 1
  | n + 1, A =>
    (List.finRange (n + 1)).foldl
      (fun acc c =>
        let sgn : Int := if c.val % 2 = 0 then 1 else -1
        acc + sgn * A ⟨0, Nat.zero_lt_succ n⟩ c * detInt n (minor0 A c)) 0

/-- Block-diagonal witness matrix `W_n = diag(I_{n-2}, J_2)`. -/
def witnessMat (n : Nat) (i j : Fin n) : Int :=
  if n - 2 ≤ i.val ∧ n - 2 ≤ j.val then 1
  else if i.val = j.val then 1
  else 0

-- ============================================================================
-- Catalytic Algebra (`PVsNP.CatalyticAlgebra`)
-- ============================================================================

/-- Elementary reversible instructions on an unbounded integer register bank. -/
inductive CatInstr where
  | addVal (dst : Nat) (v : Int)
  | subVal (dst : Nat) (v : Int)
  | addMul (dst r1 r2 : Nat)
  | subMul (dst r1 r2 : Nat)
  deriving Repr, DecidableEq

/-- Register bank state mapping register index to exact unbounded integer. -/
abbrev RegState := Nat → Int

/-- Update a single register. -/
def setReg (s : RegState) (r : Nat) (v : Int) : RegState :=
  fun i => if i = r then v else s i

/-- Execute one elementary catalytic instruction. -/
def execInstr (s : RegState) : CatInstr → RegState
  | .addVal dst v => setReg s dst (s dst + v)
  | .subVal dst v => setReg s dst (s dst - v)
  | .addMul dst r1 r2 => setReg s dst (s dst + s r1 * s r2)
  | .subMul dst r1 r2 => setReg s dst (s dst - s r1 * s r2)

/-- Execute a straight-line catalytic program. -/
def execProg (prog : List CatInstr) (s : RegState) : RegState :=
  prog.foldl execInstr s

/-- An instruction is well-formed if bilinear multiply-accumulate never reads its own destination. -/
def CatInstr.WellFormed : CatInstr → Prop
  | .addVal _ _ => True
  | .subVal _ _ => True
  | .addMul dst r1 r2 => dst ≠ r1 ∧ dst ≠ r2
  | .subMul dst r1 r2 => dst ≠ r1 ∧ dst ≠ r2

/-- Exact inverse of a single elementary instruction. -/
def invertInstr : CatInstr → CatInstr
  | .addVal dst v => .subVal dst v
  | .subVal dst v => .addVal dst v
  | .addMul dst r1 r2 => .subMul dst r1 r2
  | .subMul dst r1 r2 => .addMul dst r1 r2

/-- Exact inverse of a catalytic program (reverse order, invert each op). -/
def invertProg (prog : List CatInstr) : List CatInstr :=
  (prog.reverse).map invertInstr

/-- Exact integer product of a list of integers. -/
def listProd : List Int → Int
  | [] => 1
  | x :: xs => x * listProd xs

/-- Recursive zero-workspace catalytic `d`-fold multilinear product (`d = xs.length ≥ 1`). -/
def catalyticProdProg (dst : Nat) (xs : List Int) (sign : Bool) : List CatInstr :=
  match xs with
  | [] => []
  | [x] => [if sign then .addVal dst x else .subVal dst x]
  | x :: rest =>
    let rp := rest.length
    let rlast := 0
    let posOp := if sign then CatInstr.addMul dst rp rlast else CatInstr.subMul dst rp rlast
    let negOp := if sign then CatInstr.subMul dst rp rlast else CatInstr.addMul dst rp rlast
    let pPlus := catalyticProdProg rp rest true
    let pMinus := catalyticProdProg rp rest false
    pPlus ++
    [.addVal rlast x, posOp] ++
    pMinus ++
    [negOp, .subVal rlast x] ++
    pPlus ++
    [negOp] ++
    pMinus ++
    [posOp]

end

-- Exposed public definitions from `PVsNP.CircuitPhaseTransition`
@[expose] public def compileMonotoneAux :
    (vars : List Nat) → (f : List Bool → Bool) → (base : Nat) → List GateOp × Nat
  | [], f, base => ([.const (f [])], base)
  | v :: vs, f, base =>
    let r0 := compileMonotoneAux vs (fun rest => f (false :: rest)) base
    let base1 := base + r0.1.length
    let r1 := compileMonotoneAux vs (fun rest => f (true :: rest)) base1
    let base2 := base1 + r1.1.length
    let wAnd := base2
    let wOr := base2 + 1
    (r0.1 ++ r1.1 ++ [.and v r1.2, .or wAnd r0.2], wOr)

@[expose] public def weightedSum : List Nat → List Bool → Nat
  | [], _ => 0
  | _, [] => 0
  | w :: ws, b :: bs => (if b then w else 0) + weightedSum ws bs

@[expose] public def weightedThreshFn (weights : List Nat) (thresh : Nat) (bits : List Bool) : Bool :=
  decide (thresh ≤ weightedSum weights bits)

@[expose] public def markovBitsStage (k : Nat) : (t : Nat) → (base : Nat) → List GateOp × List Nat
  | 0, _ => ([], [])
  | t + 1, base =>
    let prev := markovBitsStage k t base
    let base1 := base + prev.1.length
    let n := 2 ^ k - 1
    let bitPos := k - 1 - t
    let inWires := List.range n
    let allVars := inWires ++ prev.2
    let prevWeights := (List.range t).map (fun r => 2 ^ (k - 1 - r))
    let allWeights := List.replicate n 1 ++ prevWeights
    let thresh := 2 ^ k - 2 ^ bitPos
    let mon := compileMonotoneAux allVars (weightedThreshFn allWeights thresh) base1
    let wNot := base1 + mon.1.length
    (prev.1 ++ mon.1 ++ [.not mon.2], prev.2 ++ [wNot])

@[expose] public def markovOutLayer (k : Nat) (negWires : List Nat) :
    (idx count base : Nat) → List GateOp × List Nat
  | _, 0, _ => ([], [])
  | idx, count + 1, base =>
    let n := 2 ^ k - 1
    let otherIn := (List.range n).filter (fun j => j != idx)
    let allVars := otherIn ++ negWires
    let bitWeights := (List.range k).map (fun r => 2 ^ (k - 1 - r))
    let allWeights := List.replicate otherIn.length 1 ++ bitWeights
    let mon := compileMonotoneAux allVars (weightedThreshFn allWeights (2 ^ k - 1)) base
    let rest := markovOutLayer k negWires (idx + 1) count (base + mon.1.length)
    (mon.1 ++ rest.1, mon.2 :: rest.2)

/-- Complete explicit Markov (1957) `k`-NOT-gate inverter for `n = 2^k - 1` inputs. -/
@[expose] public def markovInverter (k : Nat) : List GateOp × List Nat :=
  let n := 2 ^ k - 1
  let bits := markovBitsStage k k n
  let out := markovOutLayer k bits.2 0 n (n + bits.1.length)
  (bits.1 ++ out.1, out.2)

/-- Dual-rail De Morgan wire map. -/
@[expose] public def dualRailMap (n : Nat) (invOuts : List Nat) (dualBase : Nat) (w : Nat) : Nat × Nat :=
  if w < n then (w, invOuts.getD w 0)
  else (dualBase + 2 * (w - n), dualBase + 2 * (w - n) + 1)

@[expose] public def fischerTranslateAux (n : Nat) (invOuts : List Nat) (dualBase : Nat)
    (gs : List GateOp) : List GateOp :=
  gs.foldr (fun g ih =>
    let pair := fun w => dualRailMap n invOuts dualBase w
    let emit : List GateOp := GateOp.casesOn g
      (fun b => [.const b, .const (!b)])
      (fun i j =>
        let pi := pair i
        let pj := pair j
        [.and pi.1 pj.1, .or pi.2 pj.2])
      (fun i j =>
        let pi := pair i
        let pj := pair j
        [.or pi.1 pj.1, .and pi.2 pj.2])
      (fun i =>
        let pi := pair i
        [.or pi.2 pi.2, .or pi.1 pi.1])
    emit ++ ih) []

/-- Fischer (1975) universal `k`-NOT-gate compiler for arbitrary circuits on `n = 2^k - 1` inputs. -/
@[expose] public def fischerCompile (k : Nat) (gs : List GateOp) : List GateOp :=
  let n := 2 ^ k - 1
  let inv := markovInverter k
  let dualBase := n + inv.1.length
  inv.1 ++ fischerTranslateAux n inv.2 dualBase gs

end PVsNP

namespace Challenge

open PVsNP

@[expose] public section

/-- C1: Non-vacuity of the Oracle Turing Machine complexity classes (`P^O ⊆ NP^O`). -/
def PSubsetNPStmt : Prop :=
  ∀ (O : Oracle) (L : Language), InP O L → InNP O L

/-- C2: Baker–Gill–Solovay (1975) Relativization Barrier:
    oracles `A` (collapse) and `B` (separation) for `P^O` vs `NP^O`. -/
def BakerGillSolovayStmt : Prop :=
  (∃ A : Oracle, ∀ L : Language, InP A L ↔ InNP A L) ∧
  (∃ B : Oracle, ∃ L : Language, InNP B L ∧ ¬ InP B L)

/-- C3: Razborov–Rudich (1997) Natural Proofs break PRFs (exact integer bound). -/
def NaturalProofBreaksPRFStmt : Prop :=
  ∀ {n k numer denom : Nat} (P : PRFFamily n k) (C : CombProperty) (F : List Bool → Prop),
    IsLarge C n numer denom →
    IsUsefulAgainst C n F →
    (∀ key : List Bool, key.length = k → F (P.eval key)) →
    prfCount P C = 0 ∧ BreaksPRFWithAdv P C numer denom

/-- C4: Finite Hybrid Telescoping Bound (exact integer GGM hybrid lemma). -/
def HybridTelescopingStmt : Prop :=
  ∀ (m B : Nat) (a : Nat → Int),
    m * B < Int.natAbs (a 0 - a m) →
    ∃ i : Nat, i < m ∧ B < Int.natAbs (a i - a (i + 1))

/-- C5: Non-vacuity of Natural Proofs (`nonConstantProp` has density `≥ 1/2` for all `n ≥ 1`). -/
def NaturalProofNonvacuousStmt : Prop :=
  ∀ n : Nat, 1 ≤ n →
    IsLarge nonConstantProp n 1 2 ∧ IsUsefulAgainst nonConstantProp n IsConstantTT

/-- C6: Infinite maximally contextual odd-cycle XOR-2SAT family inside `P`. -/
def OddCycleContextualStmt : Prop :=
  ∀ k : Nat, IsMaximallyContextual (oddCycleSystem k)

/-- C7: Mermin–Peres `3×3` quantum contextuality gadget is maximally contextual in `XOR-3SAT ⊆ P`. -/
def MerminPeresContextualStmt : Prop :=
  IsMaximallyContextual merminPeresSystem

/-- C8: Tractable Schaefer CSP polymorphism witnesses (`XOR`, `Horn`, `Dual-Horn`, `2-SAT`). -/
def TractablePolymorphismsStmt : Prop :=
  (∀ rhs, Preserves3 (RXor3 rhs) opMaltsev) ∧
  Preserves3 RHorn opAnd ∧
  Preserves3 RDualHorn opOr ∧
  (∀ p q, Preserves2 (R2Clause p q) opMajority)

/-- C9: Inclusion-Minimal All-Arity Rigidity of Monotone 3-SAT `{R000, R111}`. -/
def Monotone3SATRigidStmt : Prop :=
  (∀ (k : Nat) (f : (Fin k → Bool) → Bool), Preserves3 R000 f → Preserves3 R111 f → IsProjection f) ∧
  (∀ k : Nat,
    (Preserves3 R000 (fun (_ : Fin k → Bool) => true) ∧ ¬ IsProjection (fun (_ : Fin k → Bool) => true)) ∧
    (Preserves3 R111 (fun (_ : Fin k → Bool) => false) ∧ ¬ IsProjection (fun (_ : Fin k → Bool) => false)))

/-- C10: Markov (1957) exact bounded-negation phase transition (both lower & upper bounds). -/
def MarkovInverterTightStmt : Prop :=
  (∀ (n r : Nat), 2 ^ r ≤ n → ∀ (gs : List GateOp), notCount gs ≤ r → ∀ (outs : Fin n → Nat),
    ¬ ComputesInverter n gs outs) ∧
  (∀ k : Nat, notCount (markovInverter k).1 = k ∧
    ∃ outs : Fin (2 ^ k - 1) → Nat, ComputesInverter (2 ^ k - 1) (markovInverter k).1 outs)

/-- C11: Fischer (1975) universal reduction of any circuit on `2^k - 1` bits to `k` NOT gates. -/
def FischerReductionStmt : Prop :=
  ∀ (k : Nat) (gs : List GateOp),
    (∀ (t : Nat) (ht : t < gs.length),
      match gs[t]'ht with
      | .const _ => True
      | .and i j => i < (2 ^ k - 1) + t ∧ j < (2 ^ k - 1) + t
      | .or i j => i < (2 ^ k - 1) + t ∧ j < (2 ^ k - 1) + t
      | .not i => i < (2 ^ k - 1) + t) →
    notCount (fischerCompile k gs) = k ∧
    ∀ w < (2 ^ k - 1) + gs.length,
      let outWire := (dualRailMap (2 ^ k - 1) (markovInverter k).2 ((2 ^ k - 1) + (markovInverter k).1.length) w).1
      ∀ x : List Bool, x.length = 2 ^ k - 1 →
        (evalCircuit x (fischerCompile k gs)).getD outWire false = (evalCircuit x gs).getD w false

/-- C12: Schnorr / Boyar–Peralta Multiplicative Complexity degree bound & `MC(AND_n) ≥ n - 1`. -/
def MultiplicativeComplexityStmt : Prop :=
  (∀ (n : Nat) (gs : List XorAndOp) (w : Nat),
    HasF2DegLe n (fun x => (evalXorAndCircuit (vecToBits x) gs).getD w false) (andCount gs + 1)) ∧
  (∀ (n : Nat), 1 ≤ n → ∀ (gs : List XorAndOp) (w : Nat),
    (∀ x : Fin n → Bool, (evalXorAndCircuit (vecToBits x) gs).getD w false = andN n x) →
    n - 1 ≤ andCount gs)

/-- C13: Characteristic-2 Permanent/Determinant collapse vs separation over `ℤ` and `ℤ/pℤ` (`p ≥ 3`). -/
def PermDetChar2Stmt : Prop :=
  (∀ (n : Nat) (A : Fin n → Fin n → Int), permInt n A % 2 = detInt n A % 2) ∧
  (∀ (n : Nat), 2 ≤ n →
    permInt n (witnessMat n) = 2 ∧
    detInt n (witnessMat n) = 0 ∧
    (∀ p : Int, 3 ≤ p → permInt n (witnessMat n) % p ≠ detInt n (witnessMat n) % p))

/-- C14: Catalytic zero-workspace reversible algebra (bijective reversibility + exact `d`-fold product). -/
def CatalyticAlgebraStmt : Prop :=
  (∀ (prog : List CatInstr), (∀ i ∈ prog, i.WellFormed) → ∀ s : RegState,
    execProg (invertProg prog) (execProg prog s) = s) ∧
  (∀ (xs : List Int), xs ≠ [] → ∀ (dst : Nat), xs.length ≤ dst → ∀ (sign : Bool) (s : RegState),
    (∀ i ∈ catalyticProdProg dst xs sign, i.WellFormed) ∧
    execProg (catalyticProdProg dst xs sign) s =
      setReg s dst (s dst + (if sign then 1 else -1) * listProd xs) ∧
    (catalyticProdProg dst xs sign).length + 2 = 3 * 4 ^ (xs.length - 1))

/-- Master Conjunction of all 14 formalized frontier claims. -/
def AllFrontierTheoremsStmt : Prop :=
  PSubsetNPStmt ∧
  BakerGillSolovayStmt ∧
  NaturalProofBreaksPRFStmt ∧
  HybridTelescopingStmt ∧
  NaturalProofNonvacuousStmt ∧
  OddCycleContextualStmt ∧
  MerminPeresContextualStmt ∧
  TractablePolymorphismsStmt ∧
  Monotone3SATRigidStmt ∧
  MarkovInverterTightStmt ∧
  FischerReductionStmt ∧
  MultiplicativeComplexityStmt ∧
  PermDetChar2Stmt ∧
  CatalyticAlgebraStmt

end

end Challenge

namespace PVsNP.Palomar

open Challenge

public theorem prove_p_subset_np : PSubsetNPStmt := by sorry
public theorem prove_baker_gill_solovay : BakerGillSolovayStmt := by sorry
public theorem prove_natural_proof_breaks_prf : NaturalProofBreaksPRFStmt := by sorry
public theorem prove_hybrid_telescoping : HybridTelescopingStmt := by sorry
public theorem prove_natural_proof_nonvacuous : NaturalProofNonvacuousStmt := by sorry
public theorem prove_odd_cycle_contextual : OddCycleContextualStmt := by sorry
public theorem prove_mermin_peres_contextual : MerminPeresContextualStmt := by sorry
public theorem prove_tractable_polymorphisms : TractablePolymorphismsStmt := by sorry
public theorem prove_monotone_3sat_rigid : Monotone3SATRigidStmt := by sorry
public theorem prove_markov_inverter_tight : MarkovInverterTightStmt := by sorry
public theorem prove_fischer_reduction : FischerReductionStmt := by sorry
public theorem prove_multiplicative_complexity : MultiplicativeComplexityStmt := by sorry
public theorem prove_perm_det_char2 : PermDetChar2Stmt := by sorry
public theorem prove_catalytic_algebra : CatalyticAlgebraStmt := by sorry
public theorem prove_all_frontier_theorems : AllFrontierTheoremsStmt := by sorry

end PVsNP.Palomar
