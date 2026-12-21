import Color
namespace Broadcast.Four
open Classical Color
noncomputable section
set_option maxHeartbeats 1000000
variable {V A B : Type} {k : Nat} {E : V → V → Prop} {s : V}

theorem ndDistinct {L : List A} {f : A → B} (nd : L.Nodup) (h : Distinct L f) :
    (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih nd (fun b hb c hc => h b (by simp [hb]) c (by simp [hc]))⟩
    intro e
    obtain ⟨b,hb,hx⟩ := List.mem_map.mp e
    exact no ((h b (by simp [hb]) a (by simp) hx) ▸ hb)

theorem small (L : List (Fin k)) (nd : L.Nodup) : L.length ≤ k := by
  by_cases h : L.length≤k
  · exact h
  obtain ⟨a,_,no⟩ := longer L (fins k) nd (by rw [finsLen]; omega)
  exact False.elim (no (inFins a))

theorem pad (L : List (Fin k)) (nd : L.Nodup) (h : k≤L.length+2) (pos : 0<k) :
    ∃ a b : Fin k, ∀ c : Fin k, c ∈ L ∨ c=a ∨ c=b := by
  by_cases m : ∃ a : Fin k, a ∉ L
  · obtain ⟨a,ha⟩ := m
    have nd' := List.nodup_cons.mpr ⟨ha,nd⟩
    by_cases n : ∃ b : Fin k, b ∉ a::L
    · obtain ⟨b,hb⟩ := n
      have nd'' := List.nodup_cons.mpr ⟨hb,nd'⟩
      refine ⟨a,b,?_⟩
      intro c
      by_cases yes : c ∈ b::a::L
      · simp only [List.mem_cons] at yes
        rcases yes with e|e|e
        · exact .inr (.inr e)
        · exact .inr (.inl e)
        · exact .inl e
      have z := small _ (List.nodup_cons.mpr ⟨yes,nd''⟩)
      simp only [List.length_cons] at z; omega
    · refine ⟨a,a,?_⟩
      intro c
      have yes : c ∈ a::L := by by_cases y : c ∈ a::L; exact y; exact False.elim (n ⟨c,y⟩)
      rcases List.mem_cons.mp yes with eq|mem
      · exact .inr (.inl eq)
      · exact .inl mem
  · refine ⟨⟨0,pos⟩,⟨0,pos⟩,?_⟩
    intro c
    by_cases y : c ∈ L
    · exact .inl y
    · exact False.elim (m ⟨c,y⟩)

theorem cover (L : List (Fin k)) (nd : L.Nodup) (P : Prop)
    (h : k≤L.length+if P then 2 else 0) (pos : 0<k) :
    ∃ a b : Fin k, ∀ c : Fin k, c ∈ L ∨ (P ∧ (c=a ∨ c=b)) := by
  by_cases hp : P
  · rw [if_pos hp] at h
    obtain ⟨a,b,hc⟩ := pad L nd h pos
    exact ⟨a,b,fun c => (hc c).imp_right (fun e => ⟨hp,e⟩)⟩
  · rw [if_neg hp] at h
    refine ⟨⟨0,pos⟩,⟨0,pos⟩,?_⟩
    intro c
    by_cases yes : c ∈ L
    · exact .inl yes
    have z := small _ (List.nodup_cons.mpr ⟨yes,nd⟩)
    rw [List.length_cons] at z; omega

def owns (E : V → V → Prop) (s : V) (f : V → V → Nat → Fin k) :
    V → Nat → Nat → Prop
  | v,0,c => v=s ∧ c<k
  | v,r+1,c => owns E s f v r c ∨ ∃ u, E u v ∧ owns E s f u r c ∧ (f u v r).val=c

def execute (E : V → V → Prop) (s : V) (f : V → V → Nat → Fin k) : Route E s k :=
  ⟨owns E s f,fun u v r => (f u v r).val,fun u v r => (f u v r).isLt,
   fun _ ne _ h => ne h.1,fun _ _ _ h => Or.inl h,fun _ _ _ _ h => h⟩

def Slots (E : V → V → Prop) (s : V) (S : V → List V) (k : Nat) :=
  S s=[] ∧ (∀ v, (S v).Nodup) ∧ (∀ v, (S v).length ≤ k) ∧
  (∀ v, v≠s → k ≤ (S v).length + if E s v then 2 else 0) ∧
  (∀ v a, a ∈ S v → a≠s ∧ E s a ∧ E a v ∧ E v a)

def FourRounds (E : V → V → Prop) (s : V) (k : Nat) :=
  ∃ R : Route E s k, ∀ v, ∀ c<k, R.has v 4 c

theorem four (vs : List V) (hd : vs.Nodup) (allv : ∀ v, v ∈ vs)
    (S : V → List V) (slots : Slots E s S k) (pos : 0<k) : FourRounds E s k := by
  obtain ⟨empty,nd,len,cap,adj⟩ := slots
  obtain ⟨x,y,d,dist,give,unique⟩ := repair vs hd allv S nd len pos
  have direct : ∀ v, ∃ a b : Fin k, ∀ c : Fin k, v=s ∨ c ∈ (S v).map (y v) ∨
      (E s v ∧ (c=a ∨ c=b)) := by
    intro v
    by_cases eq : v=s
    · exact ⟨x s,x s,fun _ => Or.inl eq⟩
    have good := ndDistinct (nd v) (dist v)
    obtain ⟨a,b,h⟩ := cover _ good (E s v) (by rw [List.length_map]; exact cap v eq) pos
    exact ⟨a,b,fun c => .inr (h c)⟩
  let one := fun v => choose (direct v)
  let two := fun v => choose (choose_spec (direct v))
  let demand := fun (w a v : V) => a ∈ S v ∧ y v a ≠ x a ∧ d a v = w
  let back := fun w a => if h : ∃ v, demand w a v then y (choose h) a else x a
  let f : V → V → Nat → Fin k
    | _,v,0 => x v
    | u,v,1 => if u=s then one v else x u
    | u,v,2 => if u=s then two v else back u v
    | u,v,_ => y v u
  have src : ∀ r (c : Fin k), owns E s f s r c.val := by
    intro r c
    induction r with
    | zero => exact ⟨rfl,c.isLt⟩
    | succ r ih => exact Or.inl ih
  have second : ∀ v a, a ∈ S v → owns E s f v 2 (x a).val := by
    intro v a ha
    obtain ⟨ne,sa,av,_⟩ := adj v a ha
    refine Or.inr ⟨a,av,Or.inr ⟨s,sa,src 0 (x a),rfl⟩,?_⟩
    simp [f,ne]
  have third : ∀ v a, a ∈ S v → owns E s f a 3 (y v a).val := by
    intro v a ha
    by_cases eq : y v a = x a
    · rw [eq]
      exact Or.inl (Or.inl (Or.inr ⟨s,(adj v a ha).2.1,src 0 (x a),rfl⟩))
    obtain ⟨hw,b,hb,eb⟩ := give a v ha eq
    have ne : d a v ≠ s := by
      intro h
      rw [h,empty] at hw; simp at hw
    have sender : owns E s f (d a v) 2 (y v a).val := by
      rw [←eb]
      exact second _ _ hb
    refine Or.inr ⟨d a v,(adj (d a v) a hw).2.2.2,sender,?_⟩
    have existsReq : ∃ u, demand (d a v) a u := ⟨v,ha,eq,rfl⟩
    have chosen := choose_spec existsReq
    have e : choose existsReq=v := unique a _ _ chosen.1 ha chosen.2.1 eq chosen.2.2
    change (if d a v=s then two a else back (d a v) a).val = _
    rw [if_neg ne]
    dsimp [back]
    rw [dif_pos existsReq,e]
  refine ⟨execute E s f,?_⟩
  intro v i hi
  let c : Fin k := ⟨i,hi⟩
  change owns E s f v 4 c.val
  rcases choose_spec (choose_spec (direct v)) c with rfl|mem|⟨e,eq|eq⟩
  · exact src 4 c
  · obtain ⟨a,ha,e⟩ := List.mem_map.mp mem
    rw [←e]
    exact Or.inr ⟨a,(adj v a ha).2.2.1,third v a ha,rfl⟩
  · refine Or.inl (Or.inl (Or.inr ⟨s,e,src 1 c,?_⟩))
    change c=one v at eq
    simp [f,←eq,c]
  · refine Or.inl (Or.inr ⟨s,e,src 2 c,?_⟩)
    change c=two v at eq
    simp [f,←eq,c]

#print axioms four
end
end Broadcast.Four
