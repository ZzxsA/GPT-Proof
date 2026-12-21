import Layer
namespace Broadcast
set_option maxHeartbeats 1000000
variable {k : Nat} {ws : List Nat}

abbrev Whole (D : Block k ws) := Unit ⊕ D.V
def source (D : Block k ws) : Whole D := Sum.inl ()

def Adj (D : Block k ws) : Whole D → Whole D → Prop
  | .inl _,.inl _ => False
  | .inl _,.inr y => ∃ i, D.port i=y
  | .inr y,.inl _ => ∃ i, D.port i=y
  | .inr x,.inr y => D.E x y ∧ x≠y

def Paths {V : Type} (E : V → V → Prop) (s : V) (k T : Nat) :=
  ∀ v, v ≠ s → ∃ C : Fin k → V → V → Prop, Disj C ∧
    ∀ i, Reach (fun a b => E a b ∧ C i a b) s v T

/-- A source-only code certificate. There are at most |V| symbol labels.
    Each directed edge has at most one label, fixed across all times and targets.
    Each receiver can obtain k distinct labels by the deadline. -/
def Symbols {V : Type} (E : V → V → Prop) (s : V) (k T : Nat) :=
  ∃ n : Nat, (∃ name : Fin n → V, Inj name) ∧
    ∃ C : Fin n → V → V → Prop, Disj C ∧
      ∀ v, v ≠ s → ∃ p : Fin k → Fin n, Inj p ∧
        ∀ i, Reach (fun a b => E a b ∧ C (p i) a b) s v T

theorem symbols_paths {V : Type} {E : V → V → Prop} {s : V} {T : Nat}
    (h : Symbols E s k T) : Paths E s k T := by
  obtain ⟨_,_,C,hC,reach⟩ := h
  intro v ne
  obtain ⟨p,hp,walks⟩ := reach v ne
  refine ⟨fun i => C (p i),?_,walks⟩
  intro i j a b h1 h2
  exact hp (hC _ _ a b h1 h2)

theorem fullSymbols (D : Block k ws) (ne : ws ≠ []) :
    Symbols (Adj D) (source D) k (1+ws.length) := by
  obtain ⟨C,hC,go⟩ := D.fan
  let G : Fin (need k ws) → Whole D → Whole D → Prop
    | i,.inl _,.inr b => b=D.port i
    | i,.inr a,.inr b => C i a b
    | _,_,_ => False
  refine ⟨need k ws,⟨fun i => Sum.inr (D.port i),?_⟩,G,?_,?_⟩
  · intro a b h
    exact D.distinct ne (Sum.inr.inj h)
  · rintro i j (a|a) (b|b) e h
    · exact False.elim e
    · have ee : b = D.port i := e
      exact D.distinct ne (ee.symm.trans h)
    · exact False.elim e
    · exact hC i j a b e h
  rintro (u|v) ns
  · exact False.elim (ns (by cases u; rfl))
  obtain ⟨p,hp,walks⟩ := go v
  refine ⟨p,hp,?_⟩
  intro i
  let F := fun a b => Adj D a b ∧ G (p i) a b
  have first : Reach F (source D) (.inr (D.port (p i))) 1 :=
    .step .start ⟨⟨p i,rfl⟩,rfl⟩
  refine (walks i).extend Sum.inr ?_ first
  intro a b e
  by_cases h : a=b
  · rw [h]; exact .inl rfl
  · exact .inr ⟨⟨e.1,h⟩,e.2⟩

theorem noRoute (D : Block k ws) (b : width ws<k)
    (R : Route (Adj D) (source D) k) :
    ∃ v, v ≠ source D ∧ ∃ c < k, ¬R.has v (width ws+ws.length) c := by
  let e : D.V → Whole D := Sum.inr
  have inside : ∀ x y, Adj D (e x) (e y) → D.E x y := fun _ _ h => h.1
  have ext : External (Adj D) e D.port := by
    refine ⟨fun _ => source D,?_⟩
    rintro (u|u) _ h no ⟨v,rfl⟩
    · obtain ⟨i,eq⟩ := h
      exact ⟨⟨i,by rw [eq]⟩,by cases u; rfl⟩
    · exact False.elim (no ⟨u,rfl⟩)
  have tower := D.nested (Adj D) e (fun {_ _} h => Sum.inr.inj h) inside (fun _ => ext)
  exact routing_lower R ws (Image e) (by rintro ⟨_,h⟩; cases h) tower b

/-- Existence of finite simple undirected instances. The Symbols certificate
    is directly usable with any MDS code at the source. The lower bound
    quantifies over all Route schedules. -/
def Gap (k T deadline : Nat) : Prop :=
  ∃ (V : Type) (E : V → V → Prop) (s : V),
    SmallType V ∧ (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x) ∧
    Symbols E s k T ∧
    ∀ R : Route E s k, ∃ v, v ≠ s ∧ ∃ c < k, ¬ R.has v deadline c

theorem family (ws : List Nat) (fit : Fit ws) (ne : ws ≠ []) :
    Gap (width ws+1) (1+ws.length) (width ws+ws.length) := by
  obtain ⟨D⟩ := blocks (width ws+1) ws (by omega) fit
  refine ⟨Whole D,Adj D,source D,smSum ⟨[()],by intro u; cases u; simp⟩ D.finite,
    ?_,?_,fullSymbols D ne,noRoute D (by omega)⟩
  · rintro (x|x) h
    · exact h
    · exact h.2 rfl
  · rintro (x|x) (y|y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨D.symm _ _ h.1,Ne.symm h.2⟩

def tri : Nat → Nat
  | 0 => 0
  | n+1 => n+1+tri n

theorem twice (d : Nat) : 2 * tri d = d*(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tri,Nat.mul_add,ih,Nat.succ_mul d (d+1+1),Nat.mul_succ d (d+1)]
    omega

theorem pick (d a : Nat) (h : a≤tri d) :
    ∃ ws : List Nat, Fit ws ∧ ws.length=d ∧ width ws=a := by
  induction d generalizing a with
  | zero =>
    rw [tri] at h
    exact ⟨[],by simp [Fit,width]; omega⟩
  | succ d ih =>
    rw [tri] at h
    obtain ⟨ws,ok,l,w⟩ := ih (a-(d+1)) (by omega)
    refine ⟨min a (d+1)::ws,?_,?_,?_⟩
    · rw [Fit]; exact ⟨by omega,ok⟩
    · rw [List.length_cons,l]
    · rw [width,w]; omega

theorem main_lower (t k : Nat) (ht : 2≤t) (hk : 2≤k)
    (bound : 2*(k-1)≤(t-1)*t) : Gap k t (k+t-2) := by
  have h := twice (t-1)
  rw [show t-1+1=t by omega] at h
  obtain ⟨ws,ok,l,w⟩ := pick (t-1) (k-1) (by omega)
  have ex := family ws ok (by intro e; rw [e,List.length_nil] at l; omega)
  rw [l,w,show k-1+1=k by omega,show 1+(t-1)=t by omega,
      show k-1+(t-1)=k+t-2 by omega] at ex
  exact ex

theorem unbounded (N : Nat) :
    ∃ k T deadline, 0<T ∧ N*T ≤ deadline ∧ Gap k T deadline := by
  let d := 2*N+2
  have ht := twice d
  have hp : N*(d+1) ≤ tri d := by
    have h := Nat.mul_le_mul_right (d+1) (show 2*N ≤ d by omega)
    rw [Nat.mul_assoc] at h
    omega
  have pos : 0 < tri d := by
    dsimp [d]
    rw [tri]
    omega
  refine ⟨tri d+1,d+1,tri d+1+(d+1)-2,by omega,by omega,?_⟩
  apply main_lower _ _ (by omega) (by omega)
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,ht]
  exact Nat.le_refl _

#print axioms main_lower
#print axioms unbounded
end Broadcast
