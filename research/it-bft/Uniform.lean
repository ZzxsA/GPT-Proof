import Std
import ThreeGroups

/-!
Uniform placement (Section IV). The node list enumerates every node once.
Sets are predicates. We count their members in this list. The machine model,
legal executions and one-round decoder come from ThreeGroups.lean.

Build from this directory with Lean 4.10.0:
    lean -o ThreeGroups.olean ThreeGroups.lean
    LEAN_PATH=. lean Uniform.lean
-/

set_option autoImplicit false
namespace ITBFT.Uniform
open ITBFT.Runs
open Classical
noncomputable section

variable {I X O L : Type}

def Distinct : List I → Prop
  | [] => True
  | a :: xs => a ∉ xs ∧ Distinct xs

def size (s : I → Prop) : List I → Nat
  | [] => 0
  | i :: xs => (if s i then 1 else 0) + size s xs

theorem sizeEq (xs : List I) (s t : I → Prop)
    (eq : ∀ i, i ∈ xs → (s i ↔ t i)) : size s xs = size t xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have head := eq a (by simp)
    have tail := ih (fun i h => eq i (List.mem_cons.mpr (.inr h)))
    simp only [size, head, tail]

theorem sizePos (xs : List I) (s : I → Prop) (h : 0 < size s xs) : ∃ i, s i := by
  induction xs with
  | nil => simp [size] at h
  | cons a xs ih =>
    by_cases ha : s a
    · exact ⟨a, ha⟩
    · simp [size, ha] at h
      exact ih h

theorem complement (xs : List I) (s : I → Prop) :
    size (fun i => ¬ s i) xs + size s xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : s a <;> simp only [size, h, List.length_cons] <;> simp <;> omega

theorem diff (xs : List I) (s t : I → Prop) (h : ∀ i, t i → s i) :
    size (fun i => s i ∧ ¬ t i) xs + size t xs = size s xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases ht : t a
    · simp [size, ht, h a ht] <;> omega
    · simp [size, ht] <;> omega

theorem select (xs : List I) (s : I → Prop) (unique : Distinct xs)
    (k : Nat) (bound : k ≤ size s xs) :
    ∃ t : I → Prop, (∀ i, t i → s i ∧ i ∈ xs) ∧ size t xs = k := by
  induction xs generalizing k with
  | nil =>
    exact ⟨fun _ => False, fun _ h => h.elim, by simp [size] at *; omega⟩
  | cons a xs ih =>
    obtain ⟨absent, nodup⟩ := unique
    by_cases take : s a ∧ 0 < k
    · have bl : k - 1 ≤ size s xs := by simp [size, take.1] at bound; omega
      obtain ⟨t, inc, card⟩ := ih nodup (k - 1) bl
      refine ⟨fun i => i = a ∨ t i, ?_, ?_⟩
      · intro i hi
        rcases hi with rfl | ht
        · exact ⟨take.1, by simp⟩
        · exact ⟨(inc i ht).1, List.mem_cons.mpr (.inr (inc i ht).2)⟩
      · have tail : size (fun i => i = a ∨ t i) xs = size t xs := by
          apply sizeEq
          intro i hi
          have ne : i ≠ a := fun e => absent (e ▸ hi)
          simp [ne]
        simp [size, tail, card]
        omega
    · have bl : k ≤ size s xs := by
        by_cases ha : s a
        · exact Nat.le_trans (Nat.le_of_not_gt (fun hk => take ⟨ha, hk⟩)) (Nat.zero_le _)
        · simpa [size, ha] using bound
      obtain ⟨t, inc, card⟩ := ih nodup k bl
      refine ⟨t, fun i ht => ⟨(inc i ht).1, List.mem_cons.mpr (.inr (inc i ht).2)⟩, ?_⟩
      have notin : ¬ t a := fun ht => absent (inc a ht).2
      simp [size, notin, card]

/-- Nodes are listed once each. -/
structure Network (I : Type) where
  nodes : List I
  distinct : Distinct nodes
  complete : ∀ i, i ∈ nodes
  leader : I
  f : Nat
  k : Nat
  positive : 1 ≤ k
  upper : k ≤ f
  count : nodes.length = 2 * f + k

variable (N : Network I) (obs : X → I → O) (F : X → L)

def Legal (b : I → Prop) := size b N.nodes ≤ N.f

def AllK : Prop :=
  ∀ s : I → Prop, size s N.nodes = N.k →
    ∀ x y, (∀ i, s i → obs x i = obs y i) → F x = F y

def Separated : Prop :=
  ∀ x y, F x ≠ F y → 2 * N.f + 1 ≤ size (fun i => obs x i ≠ obs y i) N.nodes

def Conditional (r : Nat) : Prop :=
  ∃ (S M : Type) (π : Machine I X O S M L),
    π.obs = obs ∧ ∀ b, Legal N b →
      (¬ b N.leader → Forces π r F b) ∧ Agrees π r b

theorem toConditional (r : Nat) (ok : AllAt obs (Legal N) F r) :
    Conditional N obs F r := by
  obtain ⟨S, M, π, eq, h⟩ := ok
  exact ⟨S, M, π, eq, fun b hb => ⟨fun _ => (h b hb).1, (h b hb).2⟩⟩

/-- A partition is tested whether the leader belongs to the first group
(two forcing sets) or to its complement (three coupled executions). -/
theorem partitionTest (r : Nat) (ok : Conditional N obs F r)
    (a b c : I → Prop) (ha : size a N.nodes = N.k)
    (hb : size b N.nodes = N.f) (hc : size c N.nodes = N.f)
    (disjoint : ∀ i, b i → ¬ a i) (rest : ∀ i, c i ↔ ¬ a i ∧ ¬ b i)
    (x y : X) (same : ∀ i, a i → obs x i = obs y i) : F x = F y := by
  obtain ⟨S, M, π, eq, h⟩ := ok
  rw [← eq] at same
  have pos := N.positive
  have upper := N.upper
  have legalA : Legal N a := by unfold Legal; omega
  have legalB : Legal N b := Nat.le_of_eq hb
  have legalC : Legal N c := Nat.le_of_eq hc
  by_cases leaderA : a N.leader
  · have nb : ¬ b N.leader := fun z => disjoint _ z leaderA
    have nc : ¬ c N.leader := fun z => ((rest _).mp z).1 leaderA
    apply twoForcingSets π r F b c ((h b legalB).1 nb) ((h c legalC).1 nc)
      ⟨N.leader, nb, nc⟩ x y
    intro i ib ic
    exact same i (byContradiction (fun ia => ic ((rest i).mpr ⟨ia, ib⟩)))
  · let g := fun i => if a i then Group.A else if b i then Group.B else Group.C
    have ea : (fun i => g i = Group.A) = a := by
      funext i
      by_cases h1 : a i <;> by_cases h2 : b i <;> simp [g, h1, h2]
    have eb : (fun i => g i = Group.B) = b := by
      funext i
      by_cases h2 : b i
      · simp [g, h2, disjoint _ h2]
      · by_cases h1 : a i <;> simp [g, h1, h2]
    have ec : (fun i => g i = Group.C) = c := by
      funext i
      by_cases h1 : a i <;> by_cases h2 : b i <;> simp [g, h1, h2, rest i]
    have pa : ∃ i, a i := sizePos N.nodes a (by omega)
    have pb : ∃ i, b i := sizePos N.nodes b (by omega)
    have pc : ∃ i, c i := sizePos N.nodes c (by omega)
    have helper (u v : I → Prop) (hu : Legal N u) (hv : Legal N v)
        (pv : ∃ i, v i) (lv : ¬ v N.leader)
        (label : I → Group)
        (e1 : (fun i => label i = Group.A) = a)
        (e2 : (fun i => label i = Group.B) = u)
        (e3 : (fun i => label i = Group.C) = v) : F x = F y := by
      apply threeGroups π r F label
      · rw [e3]; exact (h _ hv).1 lv
      · rw [e1]; exact (h _ legalA).1 leaderA
      · rw [e2]; exact (h _ hu).2
      · change ∃ i, (fun i => label i = Group.A) i
        rw [e1]; exact pa
      · change ∃ i, (fun i => label i = Group.C) i
        rw [e3]; exact pv
      · change ∀ i, (fun i => label i = Group.A) i → π.obs x i = π.obs y i
        rw [e1]; exact same
    by_cases leaderB : b N.leader
    · exact helper b c legalB legalC pc
        (fun z => ((rest _).mp z).2 leaderB) g ea eb ec
    · let swap : Group → Group
        | .A => .A
        | .B => .C
        | .C => .B
      apply helper c b legalC legalB pb leaderB (fun i => swap (g i))
      · rw [← ea]; funext i; cases g i <;> simp [swap]
      · rw [← ec]; funext i; cases g i <;> simp [swap]
      · rw [← eb]; funext i; cases g i <;> simp [swap]

theorem necessary (r : Nat) (ok : Conditional N obs F r) : AllK N obs F := by
  intro a ha
  have n := N.count
  have comp := complement N.nodes a
  obtain ⟨b, sub, hb⟩ := select N.nodes (fun i => ¬ a i) N.distinct N.f (by omega)
  have dis : ∀ i, b i → ¬ a i := fun i h => (sub i h).1
  have dif := diff N.nodes (fun i => ¬ a i) b dis
  dsimp at dif
  exact partitionTest N obs F r ok a b (fun i => ¬ a i ∧ ¬ b i)
    ha hb (by omega) dis (fun _ => Iff.rfl)

theorem distance (test : AllK N obs F) : Separated N obs F := by
  intro x y ne
  have n := N.count
  have comp := complement N.nodes (fun i => obs x i = obs y i)
  change size (fun i => obs x i ≠ obs y i) N.nodes + _ = _ at comp
  apply byContradiction
  intro h
  obtain ⟨a, sub, ha⟩ := select N.nodes (fun i => obs x i = obs y i)
    N.distinct N.k (by omega)
  exact ne (test a ha x y (fun i hi => (sub i hi).1))

theorem unionBound (xs : List I) (s b c : I → Prop)
    (included : ∀ i, s i → b i ∨ c i) :
    size s xs ≤ size b xs + size c xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    by_cases hs : s a
    · rcases included a hs with hb | hc
      · simp [size, hs, hb]; omega
      · simp [size, hs, hc]; omega
    · simp [size, hs]; omega

theorem sufficient [Inhabited L] (sep : Separated N obs F) : AllAt obs (Legal N) F 1 := by
  apply sufficientCover obs (Legal N) F default
  intro b c hb hc x y same
  unfold Legal at hb hc
  apply byContradiction
  intro ne
  have lower := sep x y ne
  have upper := unionBound N.nodes (fun i => obs x i ≠ obs y i) b c (by
    intro i h
    by_cases ib : b i
    · exact .inl ib
    · exact .inr (byContradiction (fun ic => h (same i ib ic))))
  omega

/-- Uniform placement for arbitrary prescribed answers. The four displayed
equivalences cover both validity rules. AllAt uses the same operational
semantics and concrete one-round protocol as in ThreeGroups.lean. -/
theorem uniformPlacement [Inhabited L] :
    ((∃ r, Conditional N obs F r) ↔ AllK N obs F) ∧
    ((∃ r, AllAt obs (Legal N) F r) ↔ AllK N obs F) ∧
    (AllK N obs F ↔ Separated N obs F) ∧
    (Separated N obs F ↔ AllAt obs (Legal N) F 1) := by
  have cond : ∀ r, AllAt obs (Legal N) F r → AllK N obs F := fun r h =>
    necessary N obs F r (toConditional N obs F r h)
  have one : AllK N obs F → AllAt obs (Legal N) F 1 := fun h =>
    sufficient N obs F (distance N obs F h)
  exact ⟨⟨fun ⟨r, h⟩ => necessary N obs F r h,
           fun h => ⟨1, toConditional N obs F 1 (one h)⟩⟩,
         ⟨fun ⟨r, h⟩ => cond r h, fun h => ⟨1, one h⟩⟩,
         ⟨distance N obs F, fun h => cond 1 (sufficient N obs F h)⟩,
         ⟨sufficient N obs F, fun h => distance N obs F (cond 1 h)⟩⟩

#print axioms uniformPlacement
end
end ITBFT.Uniform
