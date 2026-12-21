import TwoFull
/- The sharp two-round examples from the original C5 / complete bipartite
   graph idea.  The only structural hypotheses are collected in Local.
   All injections are used for terminals, so the formal graph can have
   several terminals for the same (unordered) set. -/
namespace Broadcast.Tight
open Classical
noncomputable section
set_option maxHeartbeats 1200000
variable {V A B : Type} {k m : Nat} {E : V → V → Prop} {s : V}

/-- Any graph meeting the two-round reception bound admits an explicit
    two-round code.  The extra source symbol uses the point named by s. -/
theorem reception {S : V → List V} (slots : Four.Slots E s S k)
    (irr : ∀ v, ¬E v v) (F : Arithmetic B) (p : V → B) (hp : Inj p) :
    Coded E s B k 2 := by
  obtain ⟨_,nd,_,cap,adj⟩ := slots
  let val := fun (v : V) (x : Fin k → B) => F.ev k x (p v)
  let W : Wire V B k
    | u,v,0,x => if u=s then val v x else F.zero
    | u,_,1,x => if u=s then val s x else if E s u then val u x else F.zero
    | _,_,_,_ => F.zero
  refine ⟨W,?_,?_⟩
  · intro u v ne _ r x y hist
    rcases r with _|(_|r)
    · simp [W,ne]
    · by_cases h : E s u
      · simpa [W,ne,h] using hist s h 0 (by decide)
      · simp [W,ne,h]
    · rfl
  intro v ne x y hist
  have recvd : ∀ a ∈ S v, val a x=val a y := by
    intro a ha
    obtain ⟨an,sa,av,_⟩ := adj v a ha
    simpa [W,an,sa] using hist a av 1 (by decide)
  have data : ∃ L : List V, L.Nodup ∧ k ≤ L.length ∧ ∀ a ∈ L, val a x=val a y := by
    have le := cap v ne
    by_cases h : E s v
    · have sn : s ∉ S v := fun e => (adj v s e).1 rfl
      have vn : v ∉ S v := fun e => irr v (adj v v e).2.2.1
      refine ⟨v::s::S v,by simp [nd v,sn,vn,ne],?_,?_⟩
      · rw [if_pos h] at le; simpa using le
      intro a ha
      rcases List.mem_cons.mp ha with rfl|tail
      · simpa [W] using hist s h 0 (by decide)
      rcases List.mem_cons.mp tail with es|tail
      · subst a; simpa [W] using hist s h 1 (by decide)
      exact recvd _ tail
    · exact ⟨S v,nd v,by simpa [h] using le,recvd⟩
  obtain ⟨L,ld,le,haveL⟩ := data
  let j : Fin k → Fin L.length := fun i => ⟨i.val,by omega⟩
  apply F.interpolate k (fun i => p (L.get (j i))) _ x y
  · intro i; exact haveL _ (L.get_mem _ (j i).isLt)
  · intro u w e; exact Fin.ext (congrArg (@Fin.val L.length) (injGet L ld (hp e)))

structure Local (A : Type) (k : Nat) where
  vertices : List A
  nodup : vertices.Nodup
  complete : ∀ v, v ∈ vertices
  large : k < vertices.length
  row : A → List A
  simple : ∀ v, (row v).Nodup
  size : ∀ v, (row v).length + 1 = k
  self : ∀ v, v ∈ row v
  symm : ∀ a b, a ∈ row b → b ∈ row a
  meet : ∀ x y, ∃ v, x ∈ row v ∧ y ∈ row v

abbrev Ends (A : Type) (m k : Nat) :=
  {f : Fin k → Fin m × A // Inj f}

inductive Node (A : Type) (m k : Nat)
  | origin
  | relay (b : Fin m × A)
  | sink (f : Ends A m k)
open Node

def graph (H : Local A k) (m : Nat) : Node A m k → Node A m k → Prop
  | origin, relay _ => True
  | relay _, origin => True
  | relay (i,a),relay (j,b) => i=j ∧ a≠b ∧ a ∈ H.row b
  | relay x,sink f => ∃ j, f.val j=x
  | sink f,relay x => ∃ j, f.val j=x
  | _,_ => False

theorem simple (H : Local A k) (m : Nat) (v : Node A m k) : ¬graph H m v v := by
  cases v <;> simp [graph]

theorem symmetric (H : Local A k) (m : Nat) (u v : Node A m k) :
    graph H m u v → graph H m v u := by
  cases u <;> cases v <;> simp only [graph] <;> try exact id
  rintro ⟨e,n,a⟩
  exact ⟨e.symm,Ne.symm n,H.symm _ _ a⟩

theorem finite (H : Local A k) (m : Nat) : SmallType (Node A m k) := by
  have sm : SmallType (Fin m × A) := smProd (smFin _) ⟨H.vertices,H.complete⟩
  have sn := sm
  obtain ⟨P,hp⟩ := sn
  obtain ⟨L,hl⟩ := smSub (smFun sm k) Inj
  refine ⟨origin :: (P.map relay ++ L.map sink),?_⟩
  rintro (_|x|f)
  · simp
  · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨x,hp _,rfl⟩))))
  · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨f,hl _,rfl⟩))))

theorem enum (h : SmallType V) : ∃ vs : List V, vs.Nodup ∧ ∀ v, v ∈ vs := by
  have prune : ∀ L : List V, ∃ Q : List V, Q.Nodup ∧ L ⊆ Q := by
    intro L
    induction L with
    | nil => exact ⟨[],by simp,by simp⟩
    | cons v L ih =>
      obtain ⟨Q,nd,sub⟩ := ih
      by_cases h : v ∈ Q
      · exact ⟨Q,nd,fun _ e => (List.mem_cons.mp e).elim (fun t => t.symm ▸ h) (fun z => sub z)⟩
      · exact ⟨v::Q,List.nodup_cons.mpr ⟨h,nd⟩,fun _ e =>
          List.mem_cons.mpr ((List.mem_cons.mp e).imp_right (fun z => sub z))⟩
  obtain ⟨L,allL⟩ := h
  obtain ⟨Q,nd,sub⟩ := prune L
  exact ⟨Q,nd,fun v => sub (allL v)⟩

def nbr (H : Local A k) (m : Nat) : Node A m k → List (Node A m k)
  | origin => []
  | relay (i,a) => ((H.row a).erase a).map (fun b => relay (i,b))
  | sink f => (fins k).map (fun j => relay (f.val j))

theorem avail (H : Local A k) (m : Nat) : Four.Slots (graph H m) origin (nbr H m) k := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · rintro (_|⟨i,a⟩|f)
    · exact List.nodup_nil
    · exact ndMap _ (by intro u v e; exact congrArg Prod.snd (relay.inj e)) _
        ((H.simple a).erase a)
    · exact ndMap _ (by intro u v e; exact f.property (relay.inj e)) _ (finsND k)
  · rintro (_|⟨i,a⟩|f)
    · exact Nat.zero_le _
    · simp only [nbr,List.length_map,List.length_erase_of_mem (H.self a)]
      have := H.size a; omega
    · simp [nbr,finsLen]
  · rintro (_|⟨i,a⟩|f) ne
    · exact False.elim (ne rfl)
    · simp only [nbr,List.length_map,List.length_erase_of_mem (H.self a),graph,if_true]
      have := H.size a; omega
    · simp [nbr,graph,finsLen]
  · rintro (_|⟨i,a⟩|f) u hu
    · simp [nbr] at hu
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hu
      have ne : b≠a := by intro e; subst b; exact (H.simple a).not_mem_erase hb
      have adj : graph H m (relay (i,b)) (relay (i,a)) :=
        ⟨rfl,ne,List.erase_subset a _ hb⟩
      exact ⟨by simp,trivial,adj,symmetric H m _ _ adj⟩
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      exact ⟨by simp,trivial,⟨j,rfl⟩,⟨j,rfl⟩⟩

def seed (H : Local A k) (R : Route (graph H m) origin k) (i : Fin m) (a : A) :
    Fin k := ⟨R.slot origin (relay (i,a)) 0,R.valid _ _ _⟩

theorem first (H : Local A k) (R : Route (graph H m) origin k)
    (v : Node A m k) (ne : v≠origin) (c : Nat) (hc : R.has v 1 c) :
    graph H m origin v ∧ R.slot origin v 0=c := by
  rcases R.causal v 0 c ne hc with e|⟨u,h,hu,eq⟩
  · exact False.elim (R.init _ ne _ e)
  by_cases b : u=origin
  · subst u; exact ⟨h,eq⟩
  exact False.elim (R.init _ b _ hu)

/-- By the end of round two only the seeds on the closed neighborhood
    and one extra direct transmission can reach a relay. -/
theorem palette (H : Local A k) (R : Route (graph H m) origin k)
    (i : Fin m) (a : A) (c : Nat) (hc : R.has (relay (i,a)) 2 c) :
    c=R.slot origin (relay (i,a)) 1 ∨ ∃ b ∈ H.row a, (seed H R i b).val=c := by
  rcases R.causal _ 1 _ (by simp) hc with e|⟨u,h,hu,eq⟩
  · exact .inr ⟨a,H.self a,(first H R _ (by simp) c e).2⟩
  rcases u with _|⟨j,b⟩|f
  · exact .inl eq.symm
  · obtain ⟨rfl,_,hb⟩ := h
    exact .inr ⟨b,hb,(first H R _ (by simp) c hu).2⟩
  · exact False.elim (first H R _ (by simp) c hu).1

theorem collision (H : Local A k) (x : A → Fin k) :
    ∃ a b, a≠b ∧ x a=x b := by
  by_cases h : Inj x
  · have le := Four.small _ (ndMap x h _ H.nodup)
    rw [List.length_map] at le
    exact False.elim (Nat.not_lt_of_ge le H.large)
  by_cases b : ∃ a b, a≠b ∧ x a=x b
  · exact b
  refine False.elim (h ?_)
  intro u v eq
  by_cases n : u=v
  · exact n
  exact False.elim (b ⟨u,v,n,eq⟩)

theorem short (H : Local A k) (R : Route (graph H m) origin k) (i : Fin m) :
    ∃ a : A, ∃ c : Fin k, ¬ R.has (relay (i,a)) 2 c.val := by
  obtain ⟨b,d,ne,e⟩ := collision H (seed H R i)
  obtain ⟨a,hb,hd⟩ := H.meet b d
  let L := (H.row a).erase b
  let F := R.slot origin (relay (i,a)) 1 :: L.map (fun u => (seed H R i u).val)
  have bound : F.length < k := by
    simp only [F,L,List.length_cons,List.length_map,List.length_erase_of_mem hb]
    have l := H.size a
    have pos : (H.row a).length > 0 := by
      generalize H.row a = row at hb ⊢
      cases row <;> simp_all
    omega
  obtain ⟨c,_,lt,absent⟩ := miss F 0 k bound
  refine ⟨a,⟨c,by omega⟩,?_⟩
  intro hc
  apply absent
  rw [show F=R.slot origin (relay (i,a)) 1 :: L.map (fun u => (seed H R i u).val) from rfl,
      List.mem_cons]
  rcases palette H R i a c hc with h|⟨z,hz,eq⟩
  · exact .inl h
  right
  apply List.mem_map.mpr
  by_cases same : z=b
  · subst z
    exact ⟨d,(List.mem_erase_of_ne (Ne.symm ne)).mpr hd,by rw [←e]; exact eq⟩
  exact ⟨z,(List.mem_erase_of_ne same).mpr hz,eq⟩

theorem late (H : Local A k) (R : Route (graph H m) origin k)
    (big : (k-1)*k < m) (pos : 0<k) :
    ∃ f : Ends A m k, ∃ c : Fin k, ¬ R.has (sink f) 3 c.val := by
  let a := fun i => choose (short H R i)
  let x := fun i => choose (choose_spec (short H R i))
  have no : ∀ i, ¬R.has (relay (i,a i)) 2 (x i).val := fun i =>
    choose_spec (choose_spec (short H R i))
  obtain ⟨Q,nd,_,n,z,_,constant⟩ := chooseClass (fun i => [(x i).val])
    k (fins m) ((fins k).map (fun c => [c.val])) (finsND m)
    (fun i _ => List.mem_map.mpr ⟨x i,inFins _,rfl⟩)
    (by rw [List.length_map,finsLen,finsLen]; exact big)
  let ix : Fin k → Fin Q.length := fun j => ⟨j.val,by omega⟩
  let g := fun j => Q.get (ix j)
  have inj : Inj g := by
    intro u v h
    exact Fin.ext (congrArg (@Fin.val Q.length) (injGet Q nd h))
  let f : Ends A m k := ⟨fun j => (g j,a (g j)),by
    intro u v h; exact inj (congrArg Prod.fst h)⟩
  let o : Fin k := ⟨0,pos⟩
  let c := x (g o)
  have eq : ∀ j, (x (g j)).val=c.val := by
    intro j
    have h : [(x (g j)).val] = [(x (g o)).val] :=
      (constant (g j) (Q.get_mem _ (ix j).isLt)).trans
        (constant (g o) (Q.get_mem _ (ix o).isLt)).symm
    exact (List.cons.inj h).1
  refine ⟨f,c,?_⟩
  have absent : ∀ r ≤ 3, ¬R.has (sink f) r c.val := by
    intro r
    induction r with
    | zero => intro _; exact R.init _ (by simp) _
    | succ r ih =>
      intro le pr
      rcases R.causal _ r _ (by simp) pr with h|⟨u,edge,got,_⟩
      · exact ih (by omega) h
      rcases u with _|p|f'
      · exact edge
      · change ∃ j, f.val j = p at edge
        obtain ⟨j,he⟩ := edge
        subst p
        apply no (g j)
        rw [eq]
        have h : r=0 ∨ r=1 ∨ r=2 := by omega
        rcases h with rfl|rfl|rfl
        · exact R.keep _ _ _ (R.keep _ _ _ got)
        · exact R.keep _ _ _ got
        · exact got
      · exact edge
  exact absent 3 (Nat.le_refl _)

/-- A finite simple graph with eccentricity 2, routing time 4, and coding
    time 2 over any sufficiently large field. -/
def Tight (k : Nat) :=
  ∃ (V : Type) (E : V → V → Prop) (s : V),
    SmallType V ∧ (∀ v, ¬ E v v) ∧ (∀ u v, E u v → E v u) ∧
    (∀ v, Reach E s v 2) ∧ (∃ v, ¬ Reach E s v 1) ∧
    Four.FourRounds E s k ∧
    (∀ R : Route E s k, ∃ v, v ≠ s ∧ ∃ c<k, ¬R.has v 3 c) ∧
    (∀ B : Type, Arithmetic B → ∀ p : V → B, Inj p →
      Coded E s B k 2 ∧ ∀ r<2, ¬Coded E s B k r)

theorem build (H : Local A k) (pos : 0<k) : Tight k := by
  let m := (k-1)*k+1
  have fin := finite H m
  obtain ⟨L,nd,allL⟩ := enum fin
  have ok := Four.four L nd allL _ (avail H m) pos
  have fail := fun R : Route (graph H m) origin k => late H R (by dsimp [m]; omega) pos
  have far : ∃ v, ¬Reach (graph H m) origin v 1 := by
    obtain ⟨R,_⟩ := ok
    obtain ⟨f,_⟩ := fail R
    refine ⟨sink f,?_⟩
    intro h
    cases h with
    | wait p => cases p
    | step p edge => cases p; exact edge
  refine ⟨Node A m k,graph H m,origin,fin,simple H m,symmetric H m,?_,far,ok,?_,?_⟩
  · rintro (_|p|f)
    · exact Reach.start.pad (by decide)
    · exact (Reach.step Reach.start (show graph H m origin (relay p) from trivial)).pad
        (by decide)
    · let j : Fin k := ⟨0,pos⟩
      exact .step (.step .start (show graph H m origin (relay (f.val j)) from trivial))
        ⟨j,rfl⟩
  · intro R
    obtain ⟨f,c,hc⟩ := fail R
    exact ⟨sink f,by simp,c.val,c.isLt,hc⟩
  · intro B F p hp
    refine ⟨reception (avail H m) (simple H m) F p hp,?_⟩
    intro r lt
    obtain ⟨v,h⟩ := far
    exact distance_lower (v:=v) (fun e => h (e.pad (by omega))) pos p hp

def cycle (v : Fin 5) : List (Fin 5) := [v, v+1, v+4]

def five : Local (Fin 5) 4 where
  vertices := fins 5
  nodup := finsND _
  complete := inFins
  large := by rw [finsLen]; decide
  row := cycle
  simple := by decide
  size := by decide
  self := by decide
  symm := by decide
  meet := by
    have h : ∀ x y : Fin 5, ¬(∀ v, ¬(x ∈ cycle v ∧ y ∈ cycle v)) := by decide
    intro x y
    exact Classical.byContradiction (fun bad => h x y (fun v e => bad ⟨v,e⟩))

abbrev Part (d : Nat) := Bool × Fin d

def bipRow (d : Nat) (v : Part d) : List (Part d) :=
  v :: (fins d).map (fun i => (!v.1,i))

theorem bipMem {d : Nat} (a b : Part d) :
    a ∈ bipRow d b ↔ a=b ∨ a.1 ≠ b.1 := by
  rcases a with ⟨x,i⟩
  rcases b with ⟨y,j⟩
  cases x <;> cases y <;> simp [bipRow,inFins]

def bip (k : Nat) (hk : 5≤k) : Local (Part (k-2)) k where
  vertices := ((fins (k-2)).map (fun i => (false,i))) ++
    ((fins (k-2)).map (fun i => (true,i)))
  nodup := by
    have both (l : List (Fin (k-2))) (nd : l.Nodup) :
        (l.map (fun i => (false,i)) ++ (fins (k-2)).map (fun i => (true,i))).Nodup := by
      induction l with
      | nil =>
        rw [List.map_nil,List.nil_append]
        exact ndMap _ (by intro i j h; exact congrArg Prod.snd h) _ (finsND _)
      | cons i l ih =>
        obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
        simp only [List.map_cons,List.cons_append,List.nodup_cons]
        exact ⟨by simp [h],ih nd⟩
    exact both _ (finsND _)
  complete := by
    rintro ⟨x,i⟩; cases x <;> simp [inFins]
  large := by simp only [List.length_append,List.length_map,finsLen]; omega
  row := bipRow (k-2)
  simple := by
    rintro ⟨b,i⟩
    rw [bipRow,List.nodup_cons]
    exact ⟨by cases b <;> simp,ndMap _ (by intro u v h; exact congrArg Prod.snd h)
      _ (finsND _)⟩
  size := by intro v; simp only [bipRow,List.length_cons,List.length_map,finsLen]; omega
  self := by intro v; exact (bipMem _ _).mpr (.inl rfl)
  symm := by
    intro a b h
    rw [bipMem] at h ⊢
    exact h.imp Eq.symm Ne.symm
  meet := by
    intro a b
    by_cases eq : a.1=b.1
    · refine ⟨(!a.1,a.2),(bipMem _ _).mpr (.inr ?_),(bipMem _ _).mpr (.inr ?_)⟩
      · cases a with | mk x i => cases x <;> simp
      · simp only [eq]; cases b with | mk x i => cases x <;> simp
    · exact ⟨b,(bipMem _ _).mpr (.inr eq),(bipMem _ _).mpr (.inl rfl)⟩

theorem sharp_two (k : Nat) (hk : 4≤k) : Tight k := by
  by_cases h : k=4
  · subst k; exact build five (by decide)
  exact build (bip k (by omega)) (by omega)

#print axioms reception
#print axioms sharp_two
end
end Broadcast.Tight
