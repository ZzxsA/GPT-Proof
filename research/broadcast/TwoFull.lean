import Two
import Code
namespace Broadcast.Four
open Classical Color
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} {q k n m : Nat} {E : V → V → Prop} {s : V}

/-- Elementary counting on words over an alphabet of size q. -/
def pack (q : Nat) : (n : Nat) → (Fin n → Fin q) → Fin (q^n)
  | 0,_ => ⟨0,by simp⟩
  | n+1,x =>
    let t := pack q n (fun i => x i.succ)
    ⟨(x 0).val+q*t.val,by
      have h := Nat.mul_le_mul_left q (show t.val+1≤q^n from t.isLt)
      rw [Nat.mul_succ] at h
      rw [Nat.pow_succ,Nat.mul_comm (q^n)]
      have e := (x 0).isLt
      omega⟩

def unpack (pos : 0<q) : (n : Nat) → Fin (q^n) → Fin n → Fin q
  | 0,_ => fun i => Fin.elim0 i
  | n+1,t =>
    addHead ⟨t.val%q,Nat.mod_lt t.val pos⟩
      (unpack pos n ⟨t.val/q,(Nat.div_lt_iff_lt_mul pos).mpr
        (by rw [← Nat.pow_succ]; exact t.isLt)⟩)

theorem unpackPack (pos : 0<q) (n : Nat) (t : Fin (q^n)) :
    pack q n (unpack pos n t) = t := by
  induction n with
  | zero => exact Fin.ext (by have := t.isLt; simp at this; simp [pack]; omega)
  | succ n ih =>
    apply Fin.ext
    simp only [pack,unpack,addHead,Fin.cases_zero,Fin.cases_succ,ih]
    exact Nat.mod_add_div t.val q

theorem packInj (q n : Nat) : Inj (pack q n) := by
  induction n with
  | zero =>
    intro x y _
    funext i; exact Fin.elim0 i
  | succ n ih =>
    intro x y e
    let a := pack q n (fun i => x i.succ)
    let b := pack q n (fun i => y i.succ)
    have eq : (x 0).val+q*a.val = (y 0).val+q*b.val := congrArg Fin.val e
    have ha := (x 0).isLt
    have hb := (y 0).isLt
    have same : a=b := by
      apply Fin.ext
      by_cases l : a.val<b.val
      · have z := Nat.mul_le_mul_left q (show a.val+1≤b.val from l)
        rw [Nat.mul_succ] at z; omega
      by_cases g : b.val<a.val
      · have z := Nat.mul_le_mul_left q (show b.val+1≤a.val from g)
        rw [Nat.mul_succ] at z; omega
      omega
    rw [same] at eq
    funext i
    cases i using Fin.cases with
    | zero => exact Fin.ext (by omega)
    | succ i => exact congrFun (ih same) i

theorem wordsBound (big : 1<q) (f : (Fin k → Fin q) → (Fin m → Fin q)) (hf : Inj f) :
    k≤m := by
  have pos : 0<q := by omega
  let g : Fin (q^k) → Fin (q^m) := fun i => pack q m (f (unpack pos k i))
  have hg : Inj g := by
    intro i j h
    have e := hf (packInj q m h)
    have he := congrArg (pack q k) e
    rwa [unpackPack,unpackPack] at he
  have size := small _ (ndMap g hg (fins _) (finsND _))
  rw [List.length_map,finsLen] at size
  by_cases h : m<k
  · have b := (Nat.pow_lt_pow_iff_right big).mpr h
    omega
  omega

def common (vs : List V) (E : V → V → Prop) (s v : V) :=
  Color.pick vs (fun a => E s a ∧ E a v)

theorem necessary (vs : List V) (allv : ∀ v, v ∈ vs) (big : 1<q)
    (code : Coded E s (Fin q) k 2) (v : V) (ne : v≠s) :
    k ≤ (common vs E s v).length + if E s v then 2 else 0 := by
  obtain ⟨W,causal,decode⟩ := code
  let slots : List (V × Nat) :=
    ((common vs E s v).map (fun u => (u,1))) ++
      (if E s v then [(s,0),(s,1)] else [])
  let f := fun (x : Fin k → Fin q) (i : Fin slots.length) =>
    W (slots.get i).1 v (slots.get i).2 x
  have inject : Inj f := by
    intro x y h
    have agree : ∀ u j, (u,j) ∈ slots → W u v j x = W u v j y := by
      intro u j mem
      obtain ⟨i,hi⟩ := List.get_of_mem mem
      have e := congrFun h i
      dsimp only [f] at e
      rw [hi] at e
      exact e
    apply decode v ne x y
    intro u edge j lt
    by_cases eq : u=s
    · subst u
      apply agree
      dsimp [slots]
      have two : j=0 ∨ j=1 := by omega
      rcases two with rfl|rfl <;> simp [edge]
    by_cases z : j=0
    · subst j
      exact causal u v eq edge 0 x y (by intro a _ r l; omega)
    have oj : j=1 := by omega
    subst j
    by_cases adj : E s u
    · apply agree
      exact List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨u,mem_pick.mpr ⟨allv u,adj,edge⟩,rfl⟩))
    apply causal u v eq edge 1 x y
    intro a e r l
    have ns : a≠s := by intro h; subst a; exact adj e
    exact causal a u ns e r x y (by intro b _ i li; omega)
  have bd := wordsBound big f inject
  by_cases h : E s v <;> simpa [slots,h] using bd

/-- Full two-round theorem for arbitrary deterministic codes, on any
    nontrivial finite alphabet, any positive k, and finite simple graphs. -/
theorem two_rounds (vs : List V) (nd : vs.Nodup) (allv : ∀ v, v ∈ vs)
    (irr : ∀ v, ¬ E v v) (sym : ∀ u v, E u v → E v u)
    (big : 1<q) (pos : 0<k) (code : Coded E s (Fin q) k 2) : FourRounds E s k := by
  let S := fun v => if v=s then [] else (common vs E s v).take k
  apply four vs nd allv S _ pos
  refine ⟨by simp [S],?_,?_,?_,?_⟩
  · intro v
    by_cases eq : v=s
    · simp [S,eq]
    simp only [S,if_neg eq]
    exact (List.take_sublist _ _).nodup ((List.filter_sublist _).nodup nd)
  · intro v; dsimp [S]; split <;> simp [List.length_take,Nat.min_le_left]
  · intro v ne
    have b := necessary vs allv big code v ne
    simp only [S,if_neg ne,List.length_take]
    omega
  · intro v a ha
    by_cases eq : v=s
    · simp [S,eq] at ha
    simp only [S,if_neg eq] at ha
    have mem : a ∈ common vs E s v := List.mem_of_mem_take ha
    obtain ⟨_,sa,av⟩ := mem_pick.mp mem
    exact ⟨fun e => irr s (e ▸ sa),sa,av,sym a v av⟩

#print axioms two_rounds
end
end Broadcast.Four
