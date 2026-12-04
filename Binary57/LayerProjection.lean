import Binary57.LargeSupport
namespace Binary57.Symplectic
open Binary58 BinaryBasics CodeArithmetic
open Binary60.Low (supp bitCases)
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

def mate : Fin 8 → Fin 8 := ![1,0,3,2,5,4,7,6]
def switched (u : M) : M := fun i => u (mate i)
def layerPair (u v : M) := dot (switched u) v

theorem pair_standard (u v : M) : layerPair u v=stdPair 4 0 u v := by
  change _=(u 0*v 1+u 1*v 0)+((u 2*v 3+u 3*v 2)+((u 4*v 5+u 5*v 4)+((u 6*v 7+u 7*v 6)+0)))
  simp [layerPair,dot,switched,mate,Fin.sum_univ_succ]; ring

theorem pair_symmetric (u v : M) : layerPair u v=layerPair v u := by
  simp [layerPair,dot,switched,mate,Fin.sum_univ_succ]; ring

theorem pair_alt (u : M) : layerPair u u=0 := by
  unfold layerPair dot switched; simp [mate,Fin.sum_univ_succ]; ring_nf; simp [show (2:F)=0 by decide]

def synth {Y : Type*} [Fintype Y] (P : Y → M) : (Y → F) →ₗ[F] M where
  toFun x := ∑ i,x i • P i
  map_add' _ _ := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum,smul_smul]

theorem synth_single {Y : Type*} [Fintype Y] [DecidableEq Y] (P : Y → M) (a : Y) :
    synth P (Pi.single a 1)=P a := by
  change (∑ i,(Pi.single a 1 : Y → F) i • P i)=P a
  simp [Pi.single_apply,ite_smul]

theorem synthesis (f : M → F) (mat : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 4 i j)) (v : M) :
    synth (fun t : supp f => t.val) (fun y => layerPair v y.val)=v := by
  funext j
  change (∑ t : supp f,layerPair v t.val • t.val) j=v j
  rw [Finset.sum_apply]
  change (∑ t:supp f,layerPair v t.val*t.val j)=v j
  rw [Finset.sum_coe_sort (supp f) (fun x => layerPair v x*x j)]
  change (∑ x∈supp f,dot (switched v) x*x j)=_
  rw [←gram_action]; simp only [mat]
  have tab : ∀ i j : Fin 8,Cost.fieldBit (targetGram 4 i j)=(if i=mate j then 1 else 0) := by decide
  simp only [tab,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,switched]
  rw [(by decide : ∀ j : Fin 8,mate (mate j)=j)]

theorem ten_partition (f : M → F) (deg : degreeLE 6 f)
    (mat : ∀ i j,layerGram f i j=Cost.fieldBit (targetGram 4 i j)) (ten : (supp f).card=10) :
    ∃ c : supp f → F,∀ i j : supp f,i≠j → layerPair i.val j.val=if c i=c j then 1 else 0 := by
  let S := supp f
  let P := synth (fun t : S => t.val)
  let Q (i j : S) := (Pi.single i 1 : S → F) j+layerPair i.val j.val
  have ker (i : S) : Q i∈P.ker := by
    change P ((Pi.single i 1)+(fun j : S => layerPair i.val j.val))=0
    rw [map_add]; change synth _ _+synth _ _=0
    rw [synth_single,synthesis f mat]; exact (add_eq_zero_iff_eq _ _).mpr rfl
  have sym (i j : S) : Q i j=Q j i := by
    simp only [Q,Pi.single_apply,pair_symmetric i.val j.val]; by_cases h : i=j <;> simp [h,Ne.symm]
  have diag (i : S) : Q i i=1 := by simp [Q,pair_alt]
  have surj : Function.Surjective P := fun x => ⟨_,synthesis f mat x⟩
  have dim := P.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top,Module.finrank_fin_fun,Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe,ten] at dim
  have ct : Fintype.card P.ker=4 := by rw [Module.card_eq_pow_finrank (K:=F),show Module.finrank F P.ker=2 by omega]; decide
  let one : S → F := fun _ => 1
  have full : one∈P.ker := by
    change (∑ t:S,(1:F) • t.val)=0; simp only [one_smul]
    exact (Finset.sum_coe_sort S (fun t : M => t)).trans (support_sum deg (by decide))
  have lift (i j : S) (ne : i≠j) : layerPair i.val j.val=Q i j := by simp [Q,Pi.single_apply,ne,Ne.symm ne]
  by_cases all : ∀ i j,Q i j=1
  · exact ⟨fun _ => 0,fun i j ne => by rw [lift i j ne,all,if_pos rfl]⟩
  push_neg at all; obtain ⟨a,b,diff⟩ := all
  let h := Q a
  have oneA : h a=1 := diag a
  have zeroB : h b=0 := (bitCases _).resolve_right diff
  let K := P.ker
  let z : K := 0
  let u : K := ⟨one,full⟩
  let w : K := ⟨h,ker a⟩
  let basis : Word 2 → K := fun x => x 0 • u+x 1 • w
  have val (x : Word 2) (t : S) : (basis x).val t=x 0+x 1*h t := by change x 0*(1:F)+_= _; rw [mul_one]; rfl
  have inj : Function.Injective basis := by
    intro x y eq
    have p := congrArg (fun k : K => k.val b) eq; have q := congrArg (fun k : K => k.val a) eq
    change (basis x).val b=(basis y).val b at p; change (basis x).val a=(basis y).val a at q
    simp only [val,zeroB,oneA,mul_zero,add_zero,mul_one] at p q
    funext i; fin_cases i
    · exact p
    · exact add_left_cancel (p ▸ q)
  have onto : Function.Surjective basis := (Fintype.bijective_iff_injective_and_card basis).mpr ⟨inj,by change 4=Fintype.card K; exact ct.symm⟩ |>.2
  have const (i j : S) (eq : h i=h j) (k : S) : Q k i=Q k j := by
    obtain ⟨x,e⟩ := onto (⟨Q k,ker k⟩:K)
    change (Q k) i=(Q k) j
    have same : (basis x).val i=(basis x).val j := by rw [val,val,eq]
    simpa only [e] using same
  refine ⟨h,fun i j n => ?_⟩
  rw [lift i j n]
  by_cases e : h i=h j
  · rw [if_pos e,←const i j e i,diag]
  rw [if_neg e]
  have line (i j : S) (oneI : h i=1) (zeroJ : h j=0) : Q i j=0 := by
    rw [sym i j,const i a (oneI.trans oneA.symm) j,sym j a]
    exact zeroJ
  rcases bitCases (h i) with i0|i1 <;> rcases bitCases (h j) with j0|j1
  · exact (e (i0.trans j0.symm)).elim
  · rw [sym]; exact line _ _ j1 i0
  · exact line _ _ i1 j0
  · exact (e (i1.trans j1.symm)).elim

end Binary57.Symplectic
