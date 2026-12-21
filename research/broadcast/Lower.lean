/-
  Lean 4.12.0, Std only.
  Routing lower bound, conditional on the structural properties of a tower.
  Ports use lists of distinct vertices. We count ordered windows by k^w,
  so the tower can be larger than the binomial variant in the paper.
-/
import Std

namespace Broadcast

variable {V : Type} {E : V → V → Prop} {s : V} {k : Nat}

def prepend (L : List (List Nat)) : List Nat → List (List Nat)
  | [] => []
  | a :: as => L.map (List.cons a) ++ prepend L as

theorem prepend_len (L : List (List Nat)) (A : List Nat) :
    (prepend L A).length = L.length * A.length := by
  induction A with
  | nil => simp [prepend]
  | cons a as ih => simp [prepend, ih, Nat.mul_succ, Nat.add_comm]

theorem prepend_mem {a : Nat} {z : List Nat} {L : List (List Nat)}
    (hz : z ∈ L) {A : List Nat} (ha : a ∈ A) : a :: z ∈ prepend L A := by
  induction A with
  | nil => simp at ha
  | cons b bs ih =>
    rw [prepend, List.mem_append]
    rcases List.mem_cons.mp ha with eq | rest
    · exact Or.inl (List.mem_map.mpr ⟨z,hz,by rw [eq]⟩)
    · exact Or.inr (ih rest)

def words (k : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | w+1 => prepend (words k w) (List.range k)

theorem words_len (k w : Nat) : (words k w).length = k^w := by
  induction w with
  | zero => simp [words]
  | succ n ih => simp [words, prepend_len, ih, Nat.pow_succ]

theorem partition_len (xs : List V) (p : V → Bool) :
    (xs.filter p).length + (xs.filter (fun v => !(p v))).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [List.filter, hx] <;> omega

theorem chooseClass (color : V → List Nat) (m : Nat)
    (P : List V) (L : List (List Nat)) (hd : P.Nodup)
    (hc : ∀ v ∈ P, color v ∈ L)
    (hl : (m-1)*L.length < P.length) :
    ∃ Q : List V, Q.Nodup ∧ Q ⊆ P ∧ Q.length = m ∧
      ∃ z ∈ L, ∀ v ∈ Q, color v = z := by
  induction L generalizing P with
  | nil =>
    cases P with
    | nil => simp at hl
    | cons x xs => exact False.elim (by simpa using hc x (by simp))
  | cons z zs ih =>
    let p : V → Bool := fun v => decide (color v = z)
    by_cases enough : m ≤ (P.filter p).length
    · have sub : ((P.filter p).take m).Sublist P :=
        (List.take_sublist m _).trans (List.filter_sublist P)
      refine ⟨_, sub.nodup hd, sub.subset, ?_, z, by simp, ?_⟩
      · rw [List.length_take, Nat.min_eq_left enough]
      · intro v hv
        have hm := (List.mem_filter.mp (List.mem_of_mem_take hv)).2
        simpa [p] using hm
    · have sub : (P.filter (fun v => !(p v))).Sublist P := List.filter_sublist P
      have hs := partition_len P p
      rw [List.length_cons, Nat.mul_succ] at hl
      have hh : (m-1)*zs.length < (P.filter (fun v => !(p v))).length := by omega
      have cc : ∀ v ∈ P.filter (fun v => !(p v)), color v ∈ zs := by
        intro v hv
        have hne : color v ≠ z := by simpa [p] using (List.mem_filter.mp hv).2
        exact (List.mem_cons.mp (hc v (sub.subset hv))).resolve_left hne
      obtain ⟨Q,hQ,hsub,len,c,mem,good⟩ := ih _ (sub.nodup hd) cc hh
      exact ⟨Q,hQ,fun x hx => sub.subset (hsub hx),len,c,by simp [mem],good⟩

theorem miss (F : List Nat) (a n : Nat) (h : F.length < n) :
    ∃ c, a ≤ c ∧ c < a+n ∧ c ∉ F := by
  induction n generalizing a F with
  | zero => omega
  | succ n ih =>
    by_cases hm : a ∈ F
    · have hl := List.length_erase_of_mem hm
      have hp : F.length > 0 := by
        cases F with
        | nil => simp at hm
        | cons => simp
      obtain ⟨c,h1,h2,h3⟩ := ih (F.erase a) (a+1) (by omega)
      exact ⟨c,by omega,by omega,fun hh =>
        h3 ((List.mem_erase_of_ne (by omega : c ≠ a)).mpr hh)⟩
    · exact ⟨a,by omega,by omega,hm⟩

/-- Time index t in slot is the transmission from time t to time t+1.
    Idle edge slots can be filled with arbitrary indices. -/
structure Route (E : V → V → Prop) (s : V) (k : Nat) where
  has : V → Nat → Nat → Prop
  slot : V → V → Nat → Nat
  valid : ∀ u v t, slot u v t < k
  init : ∀ v, v ≠ s → ∀ c, ¬ has v 0 c
  keep : ∀ v t c, has v t c → has v (t+1) c
  causal : ∀ v t c, v ≠ s → has v (t+1) c →
    has v t c ∨ ∃ u, E u v ∧ has u t c ∧ slot u v t = c

def window (R : Route E s k) (a : V → V) (b : Nat) (v : V) :
    Nat → List Nat
  | 0 => []
  | w+1 => R.slot (a v) v (b+w) :: window R a b v w

theorem window_mem (R : Route E s k) (a : V → V) (b : Nat) (v : V) (w : Nat) :
    window R a b v w ∈ words k w := by
  induction w with
  | zero => simp [window,words]
  | succ n ih =>
    rw [window,words]
    exact prepend_mem ih (List.mem_range.mpr (R.valid _ _ _))

theorem word_len (k w : Nat) (z : List Nat) (hz : z ∈ words k w) :
    z.length = w := by
  induction w generalizing z with
  | zero => simp [words] at hz; simp [hz]
  | succ w ih =>
    rw [words] at hz
    generalize List.range k = A at hz
    induction A with
    | nil => simp [prepend] at hz
    | cons a as hA =>
      rw [prepend, List.mem_append] at hz
      rcases hz with h|h
      · obtain ⟨u,hu,eq⟩ := List.mem_map.mp h
        rw [← eq, List.length_cons, ih u hu]
      · exact hA h

/-- A walk in the induced region. -/
inductive Walk (E : V → V → Prop) (S : V → Prop) (p : V) : V → Nat → Prop
  | base : S p → Walk E S p p 0
  | step {v u : V} {d : Nat} : Walk E S p u d → E u v → S v →
      Walk E S p v (d+1)

def Small (R : Route E s k) (S : V → Prop) (b : Nat) (F : List Nat) : Prop :=
  ∀ v, S v → ∀ c, R.has v b c → c ∈ F

theorem trace (R : Route E s k) (S : V → Prop) (P : List V)
    (a : V → V) (b : Nat) (F : List Nat)
    (notSrc : ¬S s) (cut : ∀ u v, E u v → ¬S u → S v → v ∈ P ∧ u = a v)
    (start : Small R S b F) (r : Nat) :
    ∀ v, S v → ∀ c, R.has v (b+r) c → c ∉ F →
      ∃ p ∈ P, ∃ d < r, Walk E S p v d ∧ c ∈ window R a b p r := by
  induction r with
  | zero =>
    intro v hv c hc hne
    exact False.elim (hne (start v hv c hc))
  | succ r ih =>
    intro v hv c hc hne
    have ne : v ≠ s := fun h => notSrc (h ▸ hv)
    rw [← Nat.add_assoc] at hc
    rcases R.causal v (b+r) c ne hc with old | ⟨u,e,hu,copied⟩
    · obtain ⟨p,hp,d,lt,walk,w⟩ := ih v hv c old hne
      exact ⟨p,hp,d,by omega,walk,by rw [window]; exact List.mem_cons.mpr (.inr w)⟩
    · by_cases inside : S u
      · obtain ⟨p,hp,d,lt,walk,w⟩ := ih u inside c hu hne
        exact ⟨p,hp,d+1,by omega,.step walk e hv,
          by rw [window]; exact List.mem_cons.mpr (.inr w)⟩
      · obtain ⟨hp,ha⟩ := cut u v e inside hv
        rw [ha] at copied
        exact ⟨v,hp,0,by omega,.base hv,
          by rw [window]; exact List.mem_cons.mpr (.inl copied.symm)⟩

/-- Each layer has enough ports to accommodate a monochromatic subset of the
    size needed by the next layer. -/
def need (k : Nat) : List Nat → Nat
  | [] => k
  | w :: ws => (need k ws - 1) * k^w + 1

def Tower (E : V → V → Prop) (k : Nat) : List Nat → (V → Prop) → Prop
  | [], S => ∃ v, S v
  | w :: ws, S =>
    ∃ (P : List V) (a : V → V),
    P.Nodup ∧ need k (w :: ws) ≤ P.length ∧
    (∀ p ∈ P, S p) ∧
    (∀ u v, E u v → ¬S u → S v → v ∈ P ∧ u = a v) ∧
    (∀ p ∈ P, ∀ v ∈ P, ∀ d < w, Walk E S p v d → p = v) ∧
    (∀ Q : List V, Q.Nodup → Q ⊆ P → Q.length = need k ws →
      ∃ U : V → Prop, (∀ u, U u → S u) ∧
        (∀ u v, E u v → ¬U u → U v → u ∈ Q) ∧ Tower E k ws U)

def width : List Nat → Nat
  | [] => 0
  | w::ws => w + width ws

theorem descend (R : Route E s k) (ws : List Nat) (S : V → Prop)
    (b : Nat) (F : List Nat) (ns : ¬S s) (tower : Tower E k ws S)
    (base : Small R S b F) (budget : F.length + width ws < k) :
    ∃ v, S v ∧ ∃ c < k, ¬ R.has v (b + width ws + ws.length) c := by
  induction ws generalizing S b F with
  | nil =>
    rw [Tower] at tower
    rw [width] at budget
    obtain ⟨v,hv⟩ := tower
    obtain ⟨c,_,hc,absent⟩ := miss F 0 k (by omega)
    refine ⟨v,hv,c,by omega,?_⟩
    simp only [width,List.length_nil,Nat.add_zero]
    exact fun hh => absent (base v hv c hh)
  | cons w ws ih =>
    rw [Tower] at tower
    obtain ⟨P,a,nd,len,pin,cut,sep,child⟩ := tower
    have count : (need k ws-1)*(words k w).length < P.length := by
      rw [words_len]
      rw [need] at len
      exact len
    obtain ⟨Q,hQ,sub,eq,z,hz,same⟩ :=
      chooseClass (fun v => window R a b v w) (need k ws) P (words k w) nd
        (fun v _ => window_mem R a b v w) count
    obtain ⟨U,inS,inlet,down⟩ := child Q hQ sub eq
    have childNS : ¬U s := fun h => ns (inS s h)
    have narrow : ∀ p ∈ Q, ∀ c, R.has p (b+w) c → c ∈ F ++ z := by
      intro p hp c hc
      by_cases hf : c ∈ F
      · exact List.mem_append.mpr (.inl hf)
      obtain ⟨x,hx,d,hd,path,found⟩ :=
        trace R S P a b F ns cut base w p (pin p (sub hp)) c hc hf
      have he := sep x hx p (sub hp) d hd path
      rw [he,same p hp] at found
      exact List.mem_append.mpr (.inr found)
    have still : ∀ r ≤ b+w, Small R U r (F++z) := by
      intro r
      induction r with
      | zero =>
        intro _ v hv c hc
        exact False.elim (R.init v (fun h => childNS (h ▸ hv)) c hc)
      | succ r prev =>
        intro le v hv c hc
        rcases R.causal v r c (fun h => childNS (h ▸ hv)) hc with old|⟨u,e,hu,_⟩
        · exact prev (by omega) v hv c old
        by_cases mem : U u
        · exact prev (by omega) u mem c hu
        have mono : ∀ n ≥ r, R.has u n c := by
          intro n
          induction n with
          | zero =>
            intro h; have : r = 0 := by omega
            rw [← this]; exact hu
          | succ n hi =>
            intro h
            by_cases hl : r ≤ n
            · exact R.keep u n c (hi hl)
            have : n+1=r := by omega
            rw [this]; exact hu
        exact narrow u (inlet u v e mem hv) c (mono _ (by omega))
    have next : Small R U (b+w+1) (F++z) := by
      intro v hv c hc
      rcases R.causal v (b+w) c (fun h => childNS (h ▸ hv)) hc with old|⟨u,e,hu,_⟩
      · exact still _ (by omega) v hv c old
      by_cases mem : U u
      · exact still _ (by omega) u mem c hu
      exact narrow u (inlet u v e mem hv) c hu
    rw [width] at budget
    have cost : (F++z).length + width ws < k := by
      rw [List.length_append,word_len k w z hz]
      omega
    obtain ⟨v,hv,c,lt,hc⟩ := ih U (b+w+1) _ childNS down next cost
    refine ⟨v,inS v hv,c,lt,?_⟩
    rw [width,List.length_cons]
    rw [show b + (w + width ws) + (ws.length + 1) = b + w + 1 + width ws + ws.length by omega]
    exact hc

theorem routing_lower (R : Route E s k) (ws : List Nat) (S : V → Prop)
    (ns : ¬S s) (tower : Tower E k ws S) (budget : width ws < k) :
    ∃ v, v ≠ s ∧ ∃ c < k, ¬ R.has v (width ws + ws.length) c := by
  have empty : Small R S 0 [] := by
    intro v hv c hc
    exact False.elim (R.init v (fun eq => ns (eq ▸ hv)) c hc)
  obtain ⟨v,hv,c,lt,no⟩ := descend R ws S 0 [] ns tower empty (by simp [budget])
  exact ⟨v,fun eq => ns (eq ▸ hv),c,lt,by simpa using no⟩

#print axioms routing_lower
end Broadcast
