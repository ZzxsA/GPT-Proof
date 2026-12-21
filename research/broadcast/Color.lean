import TowerGraph
namespace Broadcast.Color
open Classical
noncomputable section
set_option maxHeartbeats 800000
variable {A B V : Type} {k : Nat}

def total : List Nat → Nat
  | [] => 0
  | a::l => a+total l

def sumOn (L : List A) (f : A → Nat) := total (L.map f)
def bit (P : Prop) := if P then 1 else 0
def count (L : List A) (P : A → Prop) := sumOn L (fun a => bit (P a))
def pick (L : List A) (P : A → Prop) := L.filter (fun a => decide (P a))

theorem mem_pick {a : A} {L : List A} {P : A → Prop} :
    a ∈ pick L P ↔ a ∈ L ∧ P a := by simp [pick]

theorem count_cons (a : A) (L : List A) (P : A → Prop) :
    count (a::L) P = bit (P a) + count L P := by simp [count,sumOn,total]
theorem count_nil (P : A → Prop) : count [] P = 0 := by simp [count,sumOn,total]
theorem pickLen (L : List A) (P : A → Prop) : (pick L P).length = count L P := by
  induction L with
  | nil => simp [pick,count_nil]
  | cons a l ih =>
    rw [count_cons,← ih]
    by_cases h : P a <;> simp [bit,pick,h,Nat.add_comm]

theorem countBound (L : List A) (P : A → Prop) : count L P ≤ L.length := by
  rw [←pickLen]
  exact List.length_filter_le _ _

theorem countEq {L : List A} {P Q : A → Prop}
    (h : ∀ a ∈ L, P a ↔ Q a) : count L P = count L Q := by
  unfold count sumOn
  exact congrArg total (List.map_eq_map_iff.mpr (fun a ha => congrArg bit (propext (h a ha))))

theorem insertBit (L : List A) (nd : L.Nodup) (a : A) (ha : a ∈ L) (P : A → Prop) :
    count L (fun b => P b ∨ a=b) + bit (P a) = count L P + 1 := by
  induction L with
  | nil => simp at ha
  | cons b l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [count_cons,count_cons b l P]
    rcases List.mem_cons.mp ha with eq|h
    · subst b
      have e : count l (fun b => P b ∨ a=b) = count l P := by
        apply countEq
        intro b hb
        exact or_iff_left (by intro z; subst b; exact no hb)
      rw [e]
      have one : bit (P a ∨ a=a) = 1 := by simp [bit]
      rw [one]; omega
    · have ne : a≠b := fun eq => no (eq ▸ h)
      have eq := ih nd h
      simp only [ne,or_false]
      omega

theorem maximize {X : Type} (f : X → Nat) (x : X) (n : Nat)
    (bd : ∀ y, f y ≤ n) : ∃ z, ∀ y, f y ≤ f z := by
  induction n with
  | zero => exact ⟨x,fun y => Nat.le_trans (bd y) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases h : ∃ z, f z=n+1
    · obtain ⟨z,hz⟩ := h
      exact ⟨z,fun y => by rw [hz]; exact bd y⟩
    apply ih
    intro y
    have ne : f y≠n+1 := fun e => h ⟨y,e⟩
    have := bd y; omega

def Seen (L : List A) (x : A → Fin k) (c : Fin k) :=
  ∃ a ∈ L, x a=c

def Other (L : List A) (x : A → Fin k) (a : A) (c : Fin k) :=
  ∃ b ∈ L, b≠a ∧ x b=c

def Score (L : List A) (x : A → Fin k) := count (fins k) (Seen L x)

def change (x : A → Fin k) (a : A) (c : Fin k) :=
  fun b => if b=a then c else x b

theorem changeValue (L : List A) (x : A → Fin k) (a : A) (ha : a ∈ L) (c : Fin k) :
    Score L (change x a c) + bit (Other L x a c) =
      count (fins k) (Other L x a) + 1 := by
  have val : Score L (change x a c) =
      count (fins k) (fun d => Other L x a d ∨ c=d) := by
    apply countEq
    intro d _
    constructor
    · rintro ⟨b,hb,hx⟩
      by_cases e : b=a
      · exact .inr (by simpa [change,e] using hx)
      · exact .inl ⟨b,hb,e,by simpa [change,e] using hx⟩
    · rintro (⟨b,hb,ne,hx⟩|rfl)
      · exact ⟨b,hb,by simp [change,ne,hx]⟩
      · exact ⟨a,ha,by simp [change]⟩
  rw [val]
  exact insertBit (fins k) (finsND k) c (inFins c) (Other L x a)

def Supply (S : V → List A) (x : A → Fin k) (a : A) (c : Fin k) (v : V) :=
  a ∈ S v ∧ Other (S v) x a c

def potential (vs : List V) (S : V → List A) (x : A → Fin k) :=
  sumOn vs (fun v => Score (S v) x)

theorem move (vs : List V) (S : V → List A) (x : A → Fin k) (a : A) (c : Fin k) :
    potential vs S x + count vs (Supply S x a (x a)) =
    potential vs S (change x a c) + count vs (Supply S x a c) := by
  induction vs with
  | nil => simp [potential,sumOn,total,count_nil]
  | cons v vs ih =>
    have pt : Score (S v) x + bit (Supply S x a (x a) v) =
        Score (S v) (change x a c) + bit (Supply S x a c v) := by
      by_cases ha : a ∈ S v
      · have hx : change x a (x a) = x := by
          funext b
          by_cases eq : b=a <;> simp [change,eq]
        have e := changeValue (S v) x a ha (x a)
        rw [hx] at e
        simp only [Supply,ha,true_and]
        exact e.trans (changeValue (S v) x a ha c).symm
      · have hx : Score (S v) x = Score (S v) (change x a c) := by
          apply countEq
          intro d _
          constructor
          · rintro ⟨b,hb,e⟩
            have ne : b≠a := fun h => ha (h ▸ hb)
            exact ⟨b,hb,by simp [change,ne,e]⟩
          · rintro ⟨b,hb,e⟩
            have ne : b≠a := fun h => ha (h ▸ hb)
            exact ⟨b,hb,by simpa [change,ne] using e⟩
        simp only [Supply,ha,false_and,hx]
    rw [count_cons,count_cons]
    simp only [potential,sumOn,List.map_cons,total] at ih ⊢
    omega

theorem colors (vs : List V) (S : V → List A) (pos : 0<k) :
    ∃ x : A → Fin k, ∀ a c,
      count vs (Supply S x a (x a)) ≤ count vs (Supply S x a c) := by
  have bound : ∀ y : A → Fin k, potential vs S y ≤ vs.length*k := by
    intro y
    induction vs with
    | nil => simp [potential,sumOn,total]
    | cons v vs ih =>
      have le : Score (S v) y ≤ k := Nat.le_trans (countBound _ _) (Nat.le_of_eq (finsLen k))
      simp only [potential,sumOn,List.map_cons,total,List.length_cons,Nat.succ_mul] at ih ⊢
      omega
  obtain ⟨x,opt⟩ := maximize (potential vs S) (fun _ => ⟨0,pos⟩) _ bound
  refine ⟨x,?_⟩
  intro a c
  have eq := move vs S x a c
  have h := opt (change x a c)
  omega

def Distinct (L : List A) (f : A → B) :=
  ∀ a ∈ L, ∀ b ∈ L, f a = f b → a=b

theorem longer (L K : List A) (nd : L.Nodup) (len : K.length < L.length) :
    ∃ a ∈ L, a ∉ K := by
  induction L generalizing K with
  | nil => simp at len
  | cons a l ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    by_cases h : a ∈ K
    · have hlen := List.length_erase_of_mem h
      have pos : 0<K.length := by cases K <;> simp_all
      rw [List.length_cons] at len
      obtain ⟨b,hb,absent⟩ := ih (K.erase a) nd (by omega)
      have ne : b≠a := fun e => no (e ▸ hb)
      exact ⟨b,List.mem_cons.mpr (.inr hb),fun e => absent ((List.mem_erase_of_ne ne).mpr e)⟩
    · exact ⟨a,List.mem_cons.mpr (.inl rfl),h⟩

theorem extend {L : List A} {a : A} {f : A → B} {c : B}
    (dist : Distinct (L.erase a) f) (fresh : c ∉ (L.erase a).map f) :
    Distinct L (fun b => if b=a then c else f b) := by
  intro u hu v hv e
  by_cases a1 : u=a
  · subst u
    by_cases a2 : v=a
    · exact a2.symm
    · have eq : f v=c := by simpa [a2] using e.symm
      exact False.elim (fresh (List.mem_map.mpr ⟨v,(List.mem_erase_of_ne a2).mpr hv,eq⟩))
  by_cases a2 : v=a
  · subst v
    have eq : f u=c := by simpa [a1] using e
    exact False.elim (fresh (List.mem_map.mpr ⟨u,(List.mem_erase_of_ne a1).mpr hu,eq⟩))
  exact dist u ((List.mem_erase_of_ne a1).mpr hu) v ((List.mem_erase_of_ne a2).mpr hv)
    (by simpa [a1,a2] using e)

theorem repaint (L : List A) (x : A → Fin k) (nd : L.Nodup) (len : L.length≤k) :
    ∃ y : A → Fin k, Distinct L y ∧
      ∀ a ∈ L, y a ≠ x a → Other L x a (x a) := by
  suffices ∀ m, ∀ P : List A, P.Nodup → P.length≤k → P.length≤m →
      ∃ y : A → Fin k, Distinct P y ∧
        ∀ a ∈ P, y a ≠ x a → Other P x a (x a) from this k L nd len len
  intro m
  induction m with
  | zero =>
    intro P _ _ h
    have eq : P=[] := by cases P <;> simp_all
    subst P
    exact ⟨x,by simp [Distinct],by simp⟩
  | succ m ih =>
    intro P hp hk hm
    by_cases occurs : ∃ a ∈ P, Other P x a (x a)
    · obtain ⟨a,ha,rep⟩ := occurs
      have shorter := List.length_erase_of_mem ha
      have pos : P.length>0 := by cases P <;> simp_all
      obtain ⟨y,dist,good⟩ := ih (P.erase a) (hp.erase a) (by omega) (by omega)
      obtain ⟨c,_,fresh⟩ := longer (fins k) ((P.erase a).map y) (finsND _)
        (by rw [finsLen,List.length_map]; omega)
      refine ⟨_,extend dist (c:=c) fresh,?_⟩
      intro b hb changed
      by_cases eq : b=a
      · subst b; exact rep
      obtain ⟨d,hd,ne,e⟩ := good b ((List.mem_erase_of_ne eq).mpr hb)
        (by simpa [eq] using changed)
      exact ⟨d,List.erase_subset a P hd,ne,e⟩
    · refine ⟨x,?_,by simp⟩
      intro a ha b hb eq
      by_cases e : a=b
      · exact e
      exact False.elim (occurs ⟨a,ha,b,hb,Ne.symm e,eq.symm⟩)

theorem allocate (L : List V) (pool : V → List V) (nd : L.Nodup)
    (big : ∀ a ∈ L, (pool a).Nodup ∧ L.length ≤ (pool a).length) :
    ∃ f : V → V, Distinct L f ∧ ∀ a ∈ L, f a ∈ pool a := by
  induction L with
  | nil => exact ⟨id,by simp [Distinct],by simp⟩
  | cons a L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have rest : ∀ b ∈ L, (pool b).Nodup ∧ L.length ≤ (pool b).length := by
      intro b hb
      obtain ⟨h,le⟩ := big b (List.mem_cons.mpr (.inr hb))
      rw [List.length_cons] at le
      exact ⟨h,by omega⟩
    obtain ⟨f,dist,valid⟩ := ih nd rest
    obtain ⟨ha,le⟩ := big a (List.mem_cons.mpr (.inl rfl))
    obtain ⟨b,hb,free⟩ := longer (pool a) (L.map f) ha
      (by rw [List.length_map]; rw [List.length_cons] at le; omega)
    refine ⟨fun x => if x=a then b else f x,?_,?_⟩
    · apply extend
      · simpa using dist
      · simpa using free
    intro x hx
    rcases List.mem_cons.mp hx with e|h
    · subst x; simp [hb]
    · have ne : x≠a := fun e => no (e ▸ h)
      simpa only [if_neg ne] using valid x h

/-- Sender a sends seed x(a) to receiver v. If y(v,a) differs from
    x(a), donor(a,v) can send the wanted seed back to a. Donors are
    distinct over the requests at each a, which enforces edge capacity. -/
def Repair (S : V → List A) (k : Nat) :=
  ∃ (x : A → Fin k) (y : V → A → Fin k) (donor : A → V → V),
    (∀ v, Distinct (S v) (y v)) ∧
    (∀ a v, a ∈ S v → y v a ≠ x a →
      a ∈ S (donor a v) ∧ Seen (S (donor a v)) x (y v a)) ∧
    (∀ a v w, a ∈ S v → a ∈ S w → y v a ≠ x a → y w a ≠ x a →
      donor a v = donor a w → v=w)

theorem repair (vs : List V) (hd : vs.Nodup) (allv : ∀ v, v ∈ vs)
    (S : V → List A) (nd : ∀ v, (S v).Nodup) (len : ∀ v, (S v).length ≤ k)
    (pos : 0<k) : Repair S k := by
  obtain ⟨x,supply⟩ := colors vs S pos
  have make := fun v => repaint (S v) x (nd v) (len v)
  let y := fun v => choose (make v)
  let req := fun a => pick vs (Supply S x a (x a))
  let pool := fun a v => pick vs (Supply S x a (y v a))
  have big : ∀ a, ∀ v ∈ req a, (pool a v).Nodup ∧ (req a).length ≤ (pool a v).length := by
    intro a v _
    refine ⟨(List.filter_sublist _).nodup hd,?_⟩
    dsimp [req,pool]; rw [pickLen,pickLen]
    exact supply a _
  have assign := fun a => allocate (req a) (pool a) ((List.filter_sublist _).nodup hd) (big a)
  let donor := fun a => choose (assign a)
  have inReq : ∀ a v, a ∈ S v → y v a ≠ x a → v ∈ req a := by
    intro a v ha ne
    exact mem_pick.mpr ⟨allv v,ha,(choose_spec (make v)).2 a ha ne⟩
  refine ⟨x,y,donor,fun v => (choose_spec (make v)).1,?_,?_⟩
  · intro a v ha ne
    have member := (choose_spec (assign a)).2 v (inReq a v ha ne)
    obtain ⟨_,mem,b,hb,_,eq⟩ := mem_pick.mp member
    exact ⟨mem,b,hb,eq⟩
  · intro a v w hv hw cv cw e
    exact (choose_spec (assign a)).1 v (inReq a v hv cv) w (inReq a w hw cw) e

#print axioms repair
end
end Broadcast.Color
