import Exact
import Polynomial
namespace Broadcast
/- A deterministic coded broadcast is specified extensionally, by the
   symbol on every wire for every input. Time r denotes the transmission
   from time r to time r+1. Histories exclude transmissions at time r.
   Causality is precisely the requirement that each non-source wire
   depends only on the sender's history. At delivery time a non-source
   history has at most one possible input, so decoding is well-defined. -/

variable {A V : Type} {n k T : Nat} {E : V → V → Prop} {s : V}
abbrev Wire (V A : Type) (k : Nat) := V → V → Nat → (Fin k → A) → A

def Same (E : V → V → Prop) (W : Wire V A k) (v : V) (r : Nat)
    (x y : Fin k → A) :=
  ∀ u, E u v → ∀ j, j < r → W u v j x = W u v j y

def Causal (E : V → V → Prop) (s : V) (W : Wire V A k) :=
  ∀ u v, u ≠ s → E u v → ∀ r x y, Same E W u r x y → W u v r x = W u v r y

def Decode (E : V → V → Prop) (s : V) (W : Wire V A k) (T : Nat) :=
  ∀ v, v ≠ s → ∀ x y, Same E W v T x y → x=y

def Coded (E : V → V → Prop) (s : V) (A : Type) (k T : Nat) :=
  ∃ W : Wire V A k, Causal E s W ∧ Decode E s W T

def Once (W : Wire V A k) :=
  ∀ u v r t x y z w, W u v r x ≠ W u v r y → W u v t z ≠ W u v t w → r=t

def Copies (E : V → V → Prop) (s : V) (W : Wire V A k) :=
  ∀ u v, u ≠ s → E u v → ∀ r x y, W u v r x ≠ W u v r y →
    ∃ b, E b u ∧ ∃ j, j<r ∧ ∀ z, W u v r z = W b u j z

def First (E : V → V → Prop) (s v : V) (r : Nat) :=
  Reach E s v r ∧ ∀ j<r, ¬Reach E s v j

theorem firstTime {v : V} (p : Reach E s v T) :
    ∃ r≤T, First E s v r := by
  induction T with
  | zero => exact ⟨0,Nat.le_refl _,p,by intro j lt; omega⟩
  | succ t ih =>
    by_cases e : Reach E s v t
    · obtain ⟨r,l,b⟩ := ih e
      exact ⟨r,by omega,b⟩
    exact ⟨t+1,Nat.le_refl _,p,fun j lt h => e (h.pad (by omega))⟩

theorem firstPrev {v : V} (ne : v≠s) (p : First E s v T) :
    ∃ b, E b v ∧ ∃ j, j<T ∧ First E s b j := by
  obtain ⟨walk,minimal⟩ := p
  cases walk with
  | start => exact False.elim (ne rfl)
  | @wait b t old => exact False.elim (minimal t (by omega) old)
  | @step b c t old edge =>
    exact ⟨b,edge,t,by omega,old,fun j lt hj =>
      minimal (j+1) (by omega) (Reach.step hj edge)⟩

theorem firstEq {v : V} {r : Nat} (p : First E s v r) (q : First E s v T) : r=T := by
  by_cases h : r<T
  · exact False.elim (q.2 _ h p.1)
  by_cases e : T<r
  · exact False.elim (p.2 _ e q.1)
  omega

variable (F : Arithmetic A) (pt : Fin n → A) (C : Fin n → V → V → Prop)

def Active (E : V → V → Prop) (s : V) (C : Fin n → V → V → Prop)
    (u v : V) (r : Nat) (i : Fin n) :=
  C i u v ∧ First (fun a b => E a b ∧ C i a b) s u r

open Classical in
noncomputable def packetWire (E : V → V → Prop) (s : V)
    (F : Arithmetic A) (pt : Fin n → A) (C : Fin n → V → V → Prop)
    (k : Nat) : Wire V A k :=
  fun u v r x =>
    if h : ∃ i, Active E s C u v r i then F.ev k x (pt (choose h)) else F.zero

theorem transmitted (hd : Disj C) {u v : V} {r : Nat} {i : Fin n}
    (act : Active E s C u v r i) (x : Fin k → A) :
    packetWire E s F pt C k u v r x = F.ev k x (pt i) := by
  have h : ∃ a, Active E s C u v r a := ⟨i,act⟩
  unfold packetWire
  rw [dif_pos h,hd _ i u v (Classical.choose_spec h).1 act.1]

theorem active_of_diff {u v : V} {r : Nat} {x y : Fin k → A}
    (diff : packetWire E s F pt C k u v r x ≠ packetWire E s F pt C k u v r y) :
    ∃ i, Active E s C u v r i := by
  by_cases h : ∃ i, Active E s C u v r i
  · exact h
  exact False.elim (diff (by simp only [packetWire,dif_neg h]))

theorem once (hd : Disj C) : Once (packetWire E s F pt C k) := by
  intro u v r t x y z w hx hz
  obtain ⟨i,ei,fi⟩ := active_of_diff F pt C hx
  obtain ⟨j,ej,fj⟩ := active_of_diff F pt C hz
  have eq := hd i j u v ei ej
  subst j
  exact firstEq fi fj

theorem copy (hd : Disj C) : Copies E s (packetWire E s F pt C k) := by
  intro u v ne _ r x y diff
  obtain ⟨i,ei,fi⟩ := active_of_diff F pt C diff
  obtain ⟨b,⟨e,h⟩,t,lt,prior⟩ := firstPrev ne fi
  refine ⟨b,e,t,lt,?_⟩
  intro z
  rw [transmitted F pt C hd (i:=i) ⟨ei,fi⟩,transmitted F pt C hd (i:=i) ⟨h,prior⟩]

theorem copies_causal {W : Wire V A k} (cp : Copies E s W) : Causal E s W := by
  intro u v ne edge r x y hist
  by_cases eq : W u v r x = W u v r y
  · exact eq
  obtain ⟨b,e,j,lt,h⟩ := cp u v ne edge r x y eq
  rw [h x,h y]
  exact hist b e j lt

theorem readSymbol (hd : Disj C) {v : V} (ne : v≠s) {i : Fin n}
    (p : Reach (fun a b => E a b ∧ C i a b) s v T)
    {x y : Fin k → A} (hist : Same E (packetWire E s F pt C k) v T x y) :
    F.ev k x (pt i) = F.ev k y (pt i) := by
  obtain ⟨_,le,first⟩ := firstTime p
  obtain ⟨b,⟨e,h⟩,j,lt,prior⟩ := firstPrev ne first
  have eq := hist b e j (by omega)
  rw [transmitted F pt C hd (i:=i) ⟨h,prior⟩,transmitted F pt C hd (i:=i) ⟨h,prior⟩] at eq
  exact eq

include F in
theorem encode (points : V → A) (hp : Inj points) (symbols : Symbols E s k T) :
    ∃ W : Wire V A k, Once W ∧ Copies E s W ∧ Causal E s W ∧ Decode E s W T := by
  obtain ⟨n,⟨name,hn⟩,G,hd,valid⟩ := symbols
  let f : Fin n → A := fun i => points (name i)
  have cp : Copies E s (packetWire E s F f G k) := copy F f G hd
  refine ⟨packetWire E s F f G k,once F f G hd,cp,copies_causal cp,?_⟩
  intro v ne x y h
  obtain ⟨p,inj,walks⟩ := valid v ne
  apply F.interpolate k (fun i => f (p i)) _ x y
  · intro i
    exact readSymbol F f G hd ne (walks i) h
  · intro i j eq
    exact inj (hn (hp eq))

/-- Distance is a lower bound even for unrestricted deterministic coding. -/
theorem quiet {W : Wire V A k} (cause : Causal E s W) {v : V}
    (far : ¬Reach E s v T) (x y : Fin k → A) : Same E W v T x y := by
  induction T generalizing v with
  | zero => intro u _ j lt; omega
  | succ t ih =>
    intro u e j lt
    have none : ¬Reach E s u t := fun p => far (Reach.step p e)
    have ne : u≠s := by
      intro eq
      subst u
      exact none (Reach.start.pad (Nat.zero_le _))
    apply cause u v ne e j x y
    intro b hb r hr
    exact ih none b hb r (by omega)

theorem distance_lower {v : V} (far : ¬Reach E s v T)
    (hk : 0<k) (points : V → A) (hp : Inj points) :
    ¬Coded E s A k T := by
  have ne : v≠s := by
    intro eq
    subst v
    exact far (Reach.start.pad (Nat.zero_le _))
  rintro ⟨W,cause,dec⟩
  let x : Fin k → A := fun _ => points v
  let y : Fin k → A := fun _ => points s
  have eq : x=y := dec v ne x y (quiet cause far x y)
  exact ne (hp (congrFun eq ⟨0,hk⟩))

/-- End-to-end statement. Choose any alphabet with field arithmetic
    and at least as many elements as the vertex set. The same finite
    simple graph has coding time t and routing time k+t-1.
    Only the source has to combine packets, and each directed edge has
    at most one round with a nonconstant transmission. -/
def ExactTimes (k t : Nat) : Prop :=
  ∃ (V : Type) (E : V → V → Prop) (s : V),
    SmallType V ∧ (∀ x, ¬ E x x) ∧ (∀ x y, E x y → E y x) ∧
    (∀ v, Reach E s v t) ∧ (∃ v, ¬ Reach E s v (t-1)) ∧
    (∃ R : Route E s k, ∀ v, ∀ c<k, R.has v (k+t-1) c) ∧
    (∀ R : Route E s k, ∃ v, v ≠ s ∧ ∃ c<k, ¬ R.has v (k+t-2) c) ∧
    (∀ A : Type, Arithmetic A → ∀ points : V → A, Inj points →
      (∃ W : Wire V A k, Once W ∧ Copies E s W ∧ Causal E s W ∧ Decode E s W t) ∧
      ∀ r<t, ¬ Coded E s A k r)

theorem exact_times (t k : Nat) (ht : 2≤t) (hk : 2≤k)
    (bound : 2*(k-1)≤(t-1)*t) : ExactTimes k t := by
  obtain ⟨V,G,z,sm,irr,sym,labels,reach,far,good,bad⟩ := sharp t k ht hk bound
  refine ⟨V,G,z,sm,irr,sym,reach,far,good,bad,?_⟩
  intro B field points hp
  refine ⟨encode field points hp labels,?_⟩
  intro r lt
  obtain ⟨v,no⟩ := far
  exact distance_lower (v:=v) (fun p => no (p.pad (by omega))) (by omega) points hp

theorem factor_two_false : ExactTimes 7 4 :=
  exact_times 4 7 (by decide) (by decide) (by decide)

theorem arbitrary_gain (N : Nat) :
    ∃ k t, N*t < k+t-1 ∧ ExactTimes k t := by
  let d := 2*N+2
  have e := twice d
  have h : N*(d+1) ≤ tri d := by
    have z := Nat.mul_le_mul_right (d+1) (show 2*N≤d by omega)
    rw [Nat.mul_assoc] at z
    omega
  have pos : 0<tri d := by dsimp [d]; rw [tri]; omega
  refine ⟨tri d+1,d+1,by omega,exact_times (d+1) (tri d+1) (by omega) (by omega) ?_⟩
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,e]
  exact Nat.le_refl _

#print axioms exact_times
#print axioms factor_two_false
#print axioms arbitrary_gain
end Broadcast
