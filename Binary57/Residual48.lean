import Binary57.ResidualMatch
namespace Binary57.Cost
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

def mult {I K : Type*} [Fintype I] [DecidableEq K] (h : I → K) (t : K) :=
  (Finset.univ.filter (fun i => h i=t)).card

theorem other_two (t : Word 2) (nz : t≠0) :
    ∃ u : Word 2,∀ x : Word 2,x≠0 → dot x u=if x=t then 0 else 1 :=
  (by decide : ∀ t : Word 2,t≠0 → ∃ u : Word 2,∀ x : Word 2,x≠0 → dot x u=if x=t then 0 else 1) t nz

theorem blocks48 {I : Type*} [Fintype I] [DecidableEq I] (E : Submodule F (I → F)) (H : (I → F) →ₗ[F] Word 2)
    (ker : H.ker=E) (nz : ∀ i,H (Pi.single i 1)≠0) (odd : ∃ x∈E,(hammingNorm x:F)=1)
    (fullE : ∀ i,∃ x : E,x.val i≠0) (proj : ∀ i j,i≠j → ∃ x : E,x.val i≠x.val j) :
    let h := fun i => H (Pi.single i 1)
    ∀ t : Word 2,t≠0 → 1≤mult h t ∧ 3≤(Finset.univ.filter (fun i => h i≠t)).card := by
  let h := fun i : I => H (Pi.single i 1)
  dsimp only
  intro t tn
  obtain ⟨u,lu⟩ := other_two t tn
  let S := Finset.univ.filter (fun a => h a≠t)
  have row (x : I → F) (hx : x∈E) : (∑ i∈S,x i)=0 := by
    have z : H x=0 := show x∈H.ker from ker ▸ hx
    have e := congrArg (Binary60.dotLin u) z
    rw [expand_check H,map_sum,map_zero] at e
    have term (a : I) : Binary60.dotLin u (x a • h a)=(if h a≠t then x a else 0) := by
      rw [map_smul]; change x a * dot (h a) u=_
      rw [lu (h a) (nz a)]
      change x a*(if h a=t then 0 else 1)=(if h a≠t then x a else 0)
      by_cases b : h a=t
      · rw [if_pos b,if_neg (not_not.mpr b),mul_zero]
      · rw [if_neg b,if_pos b,mul_one]
    change (∑ a,Binary60.dotLin u (x a • h a))=0 at e
    simpa only [term,←Finset.sum_filter,S] using e
  have pos (v : Word 2) (ne : v≠0) : ∃ a,h a=v := by
    obtain ⟨w,pair⟩ := other_two v ne
    by_contra! missing
    obtain ⟨x,hx,oddx⟩ := odd
    have z : H x=0 := show x∈H.ker from ker ▸ hx
    have e := congrArg (Binary60.dotLin w) z
    rw [expand_check H,map_sum,map_zero] at e
    have term (a : I) : Binary60.dotLin w (x a • h a)=x a := by
      rw [map_smul]; change x a * dot (h a) w=_
      rw [pair _ (nz _),if_neg (missing a),mul_one]
    change (∑ a,Binary60.dotLin w (x a • h a))=0 at e
    simp only [term] at e
    rw [hammingNorm,Finset.card_filter,Nat.cast_sum] at oddx
    have b (a : I) : ((if x a≠0 then 1 else 0 : ℕ):F)=x a :=
      (by decide : ∀ v : F,((if v≠0 then 1 else 0 : ℕ):F)=v) _
    simp_rw [b] at oddx
    exact zero_ne_one (e.symm.trans oddx)
  obtain ⟨a,atA⟩ := pos t tn
  refine ⟨Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,atA⟩⟩,?_⟩
  change 3≤S.card; by_contra! low
  obtain ⟨v,vn,vt⟩ := (by decide : ∀ t : Word 2,∃ v : Word 2,v≠0 ∧ v≠t) t
  obtain ⟨b,bb⟩ := pos v vn
  have mem : b∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun e => vt (bb.symm.trans e)⟩
  have ns := Finset.card_pos.mpr (show S.Nonempty from ⟨b,mem⟩)
  by_cases one : S.card=1
  · obtain ⟨i,si⟩ := Finset.card_eq_one.mp one
    obtain ⟨x,n⟩ := fullE i; have e := row x.val x.property; exact n (by simpa [si] using e)
  · obtain ⟨i,j,ij,si⟩ := Finset.card_eq_two.mp (by omega : S.card=2)
    obtain ⟨x,n⟩ := proj i j ij; have e := row x.val x.property
    have z : x.val i+x.val j=0 := by simpa [si,ij] using e
    exact n ((by decide : ∀ a b : F,a+b=0 → a=b) _ _ z)

 
def change2 (p : Fin 6) (x : Word 2) : Word 2 :=
  let b := (![![1,2],![1,3],![2,1],![2,3],![3,1],![3,2]] : Fin 6 → Fin 2 → Nat) p
  x 0 • unpack (b 0) + x 1 • unpack (b 1)

noncomputable def relabel2 (p : Fin 6) : Word 2 ≃ₗ[F] Word 2 :=
  LinearEquiv.ofBijective
    {toFun := change2 p
     map_add' := (by decide : ∀ p : Fin 6,∀ x y,change2 p (x+y)=change2 p x+change2 p y) p
     map_smul' := (by decide : ∀ p : Fin 6,∀ t : F,∀ x,change2 p (t • x)=t • change2 p x) p}
    ((by decide : ∀ p : Fin 6,Function.Bijective (change2 p)) p)

def decode2 (a b c : Nat) (t : Word 2) : Nat :=
  if t=unpack 1 then a else if t=unpack 2 then b else if t=unpack 3 then c else 0

def fixedCount2 (i : Fin 6) (t : Word 2) : Nat :=
  (((checkLabels[i.val]!).toList).filter (fun v => decide (unpack v=t))).length

 

theorem block_table : ∀ a b c : Fin 10,a.val+b.val+c.val=9 → 0<a.val → 0<b.val → 0<c.val →
    a.val+b.val≥3 → a.val+c.val≥3 → b.val+c.val≥3 →
    ∃ i : Fin 6,∃ p : Fin 6,∀ t : Word 2,decode2 a b c t=fixedCount2 i (change2 p t) := by decide +kernel

end Binary57.Cost
