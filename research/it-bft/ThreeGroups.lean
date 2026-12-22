import Init

/-!
Indistinguishability in synchronous IT-BFT.

A Record is a supported point. At time t an honest node can send a different
packet to each recipient. Only after these packets are fixed does each node
update its local state. States may store the entire history. A packet type can
include erasures. A self-packet is local computation. One can tag observations
or states by identity to use heterogeneous alphabets.

The result holds for any node type and any finite deadline. It assumes
correctness on the stated fault sets. Deriving the needed partition from
a particular fault budget and applying the result to entropy are separate steps.
-/

set_option autoImplicit false
namespace ITBFT.Runs

structure Machine (Node Record Obs State Packet Answer : Type) where
  obs : Record → Node → Obs
  start : Node → Obs → State
  send : Nat → Node → Node → State → Packet
  update : Nat → Node → State → (Node → Packet) → State
  output : Node → State → Answer

variable {Node Record Obs State Packet Answer : Type}
variable (P : Machine Node Record Obs State Packet Answer)

def initial (x : Record) (i : Node) : State := P.start i (P.obs x i)

def advance (t : Nat) (s : Node → State) (m : Node → Node → Packet)
    (j : Node) : State :=
  P.update t j (s j) (fun i => m i j)

/-- B is fixed for the entire execution. Each step records a complete packet
matrix, so a reachability proof witnesses a finite script of faulty packets.
States of faulty nodes are placeholders. Their outgoing packets are arbitrary. -/
inductive Reach (B : Node → Prop) (x : Record) : Nat → (Node → State) → Prop where
  | zero : Reach B x 0 (initial P x)
  | step {t : Nat} {s : Node → State} (prev : Reach B x t s)
      (m : Node → Node → Packet)
      (legal : ∀ i j, ¬ B i → m i j = P.send t i j (s i)) :
      Reach B x (t + 1) (advance P t s m)

def Forces (r : Nat) (F : Record → Answer) (B : Node → Prop) : Prop :=
  ∀ x s, Reach P B x r s → ∀ i, ¬ B i → P.output i (s i) = F x

def Agrees (r : Nat) (B : Node → Prop) : Prop :=
  ∀ x s, Reach P B x r s → ∀ i j, ¬ B i → ¬ B j →
    P.output i (s i) = P.output j (s j)

/-- Two executions can share one packet matrix per round when their inputs
coincide outside the union of the two fault sets. -/
theorem mixRuns (B C : Node → Prop) (x y : Record)
    (same : ∀ i, ¬ B i → ¬ C i → P.obs x i = P.obs y i) (r : Nat) :
    ∃ u v, Reach P B x r u ∧ Reach P C y r v ∧
      ∀ i, ¬ B i → ¬ C i → u i = v i := by
  letI : DecidablePred B := fun i => Classical.propDecidable (B i)
  induction r with
  | zero =>
    refine ⟨initial P x, initial P y, .zero, .zero, ?_⟩
    intro i hb hc
    exact congrArg (P.start i) (same i hb hc)
  | succ t ih =>
    obtain ⟨u, v, hu, hv, eq⟩ := ih
    let m := fun i j => if B i then P.send t i j (v i) else P.send t i j (u i)
    refine ⟨advance P t u m, advance P t v m, .step hu m ?_, .step hv m ?_, ?_⟩
    · intro i j hb
      exact if_neg hb
    · intro i j hc
      by_cases hb : B i
      · exact if_pos hb
      · simp [m, hb, eq i hb hc]
    · intro i hb hc
      simp only [advance, eq i hb hc]

/-- Two forcing sets, including the case where they overlap. -/
theorem twoForcingSets (r : Nat) (F : Record → Answer) (B C : Node → Prop)
    (forceB : Forces P r F B) (forceC : Forces P r F C)
    (outside : ∃ i, ¬ B i ∧ ¬ C i) (x y : Record)
    (same : ∀ i, ¬ B i → ¬ C i → P.obs x i = P.obs y i) : F x = F y := by
  obtain ⟨i, hb, hc⟩ := outside
  obtain ⟨u, v, hu, hv, eq⟩ := mixRuns P B C x y same r
  exact (forceB x u hu i hb).symm.trans
    ((congrArg (P.output i) (eq i hb hc)).trans (forceC y v hv i hc))

/-- Assigning one group per node enforces both coverage and disjointness. -/
inductive Group where
  | A | B | C
  deriving DecidableEq

open Group

/-- Couple runs X, Y, Z on records x, y, y with faulty groups C, A, B.
The states at A coincide in X and Z. Those at C coincide in Y and Z.
Each new packet is computed solely from states of the preceding round. -/
theorem coupleRuns (g : Node → Group) (x y : Record)
    (same : ∀ i, g i = A → P.obs x i = P.obs y i) (r : Nat) :
    ∃ u v w,
      Reach P (fun i => g i = C) x r u ∧
      Reach P (fun i => g i = A) y r v ∧
      Reach P (fun i => g i = B) y r w ∧
      (∀ i, g i = A → u i = w i) ∧ (∀ i, g i = C → v i = w i) := by
  induction r with
  | zero =>
    refine ⟨initial P x, initial P y, initial P y, .zero, .zero, .zero, ?_, ?_⟩
    · intro i hi
      exact congrArg (P.start i) (same i hi)
    · intro i _
      rfl
  | succ t ih =>
    obtain ⟨u, v, w, hu, hv, hw, ha, hc⟩ := ih
    let mx := fun i j => if g i = C then P.send t i j (w i) else P.send t i j (u i)
    let my := fun i j => if g i = A then P.send t i j (w i) else P.send t i j (v i)
    let mz := fun i j => if g i = B then
        (if g j = A then P.send t i j (u i) else P.send t i j (v i))
      else P.send t i j (w i)
    refine ⟨advance P t u mx, advance P t v my, advance P t w mz,
      .step hu mx ?_, .step hv my ?_, .step hw mz ?_, ?_, ?_⟩
    · intro i j hi
      exact if_neg hi
    · intro i j hi
      exact if_neg hi
    · intro i j hi
      exact if_neg hi
    · intro j hj
      have packets : (fun i => mx i j) = (fun i => mz i j) := by
        funext i
        cases hi : g i with
        | A => simp [mx, mz, hi, ha i hi]
        | B => simp [mx, mz, hi, hj]
        | C => simp [mx, mz, hi]
      unfold advance
      rw [ha j hj, packets]
    · intro j hj
      have packets : (fun i => my i j) = (fun i => mz i j) := by
        funext i
        cases hi : g i with
        | A => simp [my, mz, hi]
        | B => simp [my, mz, hi, hj]
        | C => simp [my, mz, hi, hc i hi]
      unfold advance
      rw [hc j hj, packets]

/-- In the paper the leader belongs to B, so validity gives forceC and
forceA. The third execution needs agreement alone. -/
theorem threeGroups (r : Nat) (F : Record → Answer) (g : Node → Group)
    (forceC : Forces P r F (fun i => g i = C))
    (forceA : Forces P r F (fun i => g i = A))
    (agreeB : Agrees P r (fun i => g i = B))
    (nonemptyA : ∃ i, g i = A) (nonemptyC : ∃ i, g i = C)
    (x y : Record) (same : ∀ i, g i = A → P.obs x i = P.obs y i) :
    F x = F y := by
  obtain ⟨a, ga⟩ := nonemptyA
  obtain ⟨c, gc⟩ := nonemptyC
  obtain ⟨u, v, w, hu, hv, hw, ha, hc⟩ := coupleRuns P g x y same r
  calc
    F x = P.output a (u a) := (forceC x u hu a (by simp [ga])).symm
    _ = P.output a (w a) := congrArg (P.output a) (ha a ga)
    _ = P.output c (w c) := agreeB y w hw a c (by simp [ga]) (by simp [gc])
    _ = P.output c (v c) := congrArg (P.output c) (hc c gc).symm
    _ = F y := forceA y v hv c (by simp [gc])

/-!
## All-execution validity and the two-set criterion

A family is an arbitrary predicate on sets of faulty nodes. It need not be
downward closed. A received vector is compatible with a source point if it
agrees outside *some* allowed fault set. This definition also works when the
set of actual discrepancies is a proper subset of a legal fault set.

The decoder uses classical choice. It specifies a deterministic function,
not a runtime bound. For finite explicitly listed supports and fault families
one can search in a fixed order. An arbitrary fallback answer handles vectors
that cannot arise at honest nodes. No probability distribution is used.
-/

def Q2 (family : (Node → Prop) → Prop) : Prop :=
  ∀ b c, family b → family c → ∃ i, ¬ b i ∧ ¬ c i

def CoverTest (obs : Record → Node → Obs) (family : (Node → Prop) → Prop)
    (F : Record → Answer) : Prop :=
  ∀ b c, family b → family c → ∀ x y,
    (∀ i, ¬ b i → ¬ c i → obs x i = obs y i) → F x = F y

/-- Existence of a deterministic protocol by the given deadline with the
specified observation map, agreement and correctness for every legal set. -/
def AllAt (obs : Record → Node → Obs) (family : (Node → Prop) → Prop)
    (F : Record → Answer) (r : Nat) : Prop :=
  ∃ (S M : Type) (π : Machine Node Record Obs S M Answer),
    π.obs = obs ∧ ∀ b, family b → Forces π r F b ∧ Agrees π r b

variable (obs : Record → Node → Obs) (family : (Node → Prop) → Prop)
variable (F : Record → Answer) (fallback : Answer)

/-- The converse is independent of the number of rounds. -/
theorem necessaryCover (q : Q2 family) (r : Nat) (solves : AllAt obs family F r) :
    CoverTest obs family F := by
  obtain ⟨S, M, π, hobs, h⟩ := solves
  rw [← hobs]
  intro b c hb hc x y same
  exact twoForcingSets π r F b c (h b hb).1 (h c hc).1 (q b c hb hc) x y same

/-- An omitted or malformed report can be represented by none. -/
def Fits (reports : Node → Option Obs) (x : Record) : Prop :=
  ∃ b, family b ∧ ∀ i, ¬ b i → reports i = some (obs x i)

noncomputable def decode (reports : Node → Option Obs) : Answer := by
  letI : Decidable (∃ x, Fits obs family reports x) := Classical.propDecidable _
  exact if h : ∃ x, Fits obs family reports x then F (Classical.choose h) else fallback

theorem decodeCorrect (test : CoverTest obs family F)
    (reports : Node → Option Obs) (x : Record) (ok : Fits obs family reports x) :
    decode obs family F fallback reports = F x := by
  have h : ∃ y, Fits obs family reports y := ⟨x, ok⟩
  unfold decode
  rw [dif_pos h]
  obtain ⟨b, hb, hy⟩ := Classical.choose_spec h
  obtain ⟨c, hc, hx⟩ := ok
  apply test b c hb hc
  intro i ib ic
  exact Option.some.inj ((hy i ib).symm.trans (hx i ic))

/-- A concrete protocol in the same machine model as the converse. Initially
each entry in a node's state holds its own observation. After the single
exchange the state is exactly the vector received by that node. -/
noncomputable def exchange :
    Machine Node Record Obs (Node → Option Obs) (Option Obs) Answer where
  obs := obs
  start := fun _ a _ => some a
  send := fun _ i _ s => s i
  update := fun _ _ _ reports => reports
  output := fun _ reports => decode obs family F fallback reports

theorem exchangeForces (test : CoverTest obs family F) (b : Node → Prop) (hb : family b) :
    Forces (exchange obs family F fallback) 1 F b := by
  intro x s run j _
  cases run with
  | step prev packets legal =>
    cases prev with
    | zero =>
      change decode obs family F fallback (fun i => packets i j) = F x
      apply decodeCorrect obs family F fallback test
      exact ⟨b, hb, fun i hi => legal i j hi⟩

/-- Achievability uses the test alone. Q² is needed in the converse. -/
theorem sufficientCover (test : CoverTest obs family F) : AllAt obs family F 1 := by
  refine ⟨Node → Option Obs, Option Obs, exchange obs family F fallback, rfl, ?_⟩
  intro b hb
  have force := exchangeForces obs family F fallback test b hb
  refine ⟨force, ?_⟩
  intro x s run i j hi hj
  exact (force x s run i hi).trans (force x s run j hj).symm

/-- All-execution validity for families with no two members covering the
network. The answer alphabet is inhabited so that a decoder can be total. -/
theorem allExecutionCover [Inhabited Answer] (q : Q2 family) :
    (∃ r, AllAt obs family F r) ↔ CoverTest obs family F := by
  constructor
  · rintro ⟨r, h⟩
    exact necessaryCover obs family F q r h
  · intro test
    exact ⟨1, sufficientCover obs family F default test⟩

/-- A single exchange suffices whenever any finite deadline suffices. -/
theorem allExecutionOneRound [Inhabited Answer] (q : Q2 family) :
    (∃ r, AllAt obs family F r) ↔ AllAt obs family F 1 := by
  constructor
  · intro h
    exact sufficientCover obs family F default ((allExecutionCover obs family F q).mp h)
  · intro h
    exact ⟨1, h⟩

#print axioms twoForcingSets
#print axioms threeGroups
#print axioms allExecutionCover
#print axioms allExecutionOneRound

end ITBFT.Runs
