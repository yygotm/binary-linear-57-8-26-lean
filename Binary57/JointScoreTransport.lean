import Binary57.OffRadScore
import Binary57.JointPriceMeaning
import Binary57.JointLocalOrder
import Binary57.BinaryScalarIndex
import Binary57.SingularProduct
import Binary57.SecantCover
import Binary57.FiveFibres
import Binary57.RootPairContribution
import Binary57.LargeCap42
import Binary57.LargeFrequencies
namespace Binary57.LocalPrices.JointCheck
open Binary58 BinaryBasics CodeArithmetic Chart Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2150000

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} (M:MassModel D v)

structure ChartMatches (M:MassModel D v) (A:Model) where
  marks:D.nConst=A.marks
  two:A.marks=13 ∨ A.marks=15
  height:∀ g i,((A.scalar g i).height:ℤ)=v (point i)
  charge:∀ g i,(A.scalar g i).charged=true
  min0:∀ g i,(A.scalar g i).minimum=0
  q:∀ i,(if A.q i then (1:F) else 0)=D.qBase (M.coord (point i))
  size:∀ g,A.size g=(D.group (dotHom (threeDirections g))).card
  sqGroup:∀ g,2∣A.size g

theorem rootTop_bound (A:Model) (J:ChartMatches M A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (i:Point) (H:Word 2→Fin 5) (e:Fin 4≃Word 2)
    (h:∀ r,((H r).val:ℤ)=D.ht (M.coord (point i)) r)
    (ord:H (e 0)≤H (e 1) ∧ H (e 1)≤H (e 2) ∧ H (e 2)≤H (e 3)) :
    ∀ j:Fin 4,
    let k:Fin 4:=if j=0 then 1 else 0
    let root:ℤ:=if A.marks=13 then 1 else 0
    22+4*(if A.q i then 1 else 0)+2*(A.height i:ℤ)-9*((H (e j)).val:ℤ)≥
      root*((H (e k)).val:ℤ) := by
  intro j
  dsimp only
  let z:=M.coord (point i)
  have nz:z≠0:=M.coord.map_ne_zero_iff.mpr (point_ne i)
  let c:=D.word z (e j)
  have cn:c≠0:=fun e=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp e))
  obtain ⟨a,on⟩:=active_bit cn
  have id:=D.total_product_at hk ev hf hi br hr empty z nz (e j) a on
  have mass:(A.height i:ℤ)=D.layerMass z:=(J.height 0 i).trans (M.off _ (point_ne i)).symm
  have bit:((D.qBase z).val:ℤ)=(if A.q i then 1 else 0):=by
    rw [←J.q]
    cases A.q i <;> decide
  rw [←mass,bit,←h] at id
  rw [←id]
  by_cases m:A.marks=13
  · rw [if_pos m,one_mul]
    have rsum:=D.root_height_sum hk ev (by omega)
    rw [J.marks,m] at rsum
    have large:9≤D.nConst:=by rw [J.marks,m]; decide
    have nn (r:Word 2) (nr:r≠0):0≤D.ht 0 r:=(D.large_root_cap hk hd ev hf hi br hr empty large r nr).1
    have r1:=nn r01 (by decide); have r2:=nn r10 (by decide); have r3:=nn r11 (by decide)
    obtain ⟨r,ne,eq⟩:∃ r:Word 2,r≠0 ∧ D.ht 0 r=1:=by
      rcases (show D.ht 0 r01=1 ∨ D.ht 0 r10=1 ∨ D.ht 0 r11=1 by omega) with r|r|r
      · exact ⟨r01,by decide,r⟩
      · exact ⟨r10,by decide,r⟩
      · exact ⟨r11,by decide,r⟩
    have lower:=D.root_pairs_le hd ev z nz (e j) a on
    have p:=Finset.single_le_sum (s:=Finset.univ.erase (0:Word 2))
      (f:=fun r=>D.ht 0 r*D.ht z (e j+r))
      (fun r mr=>mul_nonneg (nn r (Finset.mem_erase.mp mr).1)
        (height_nonneg_word hd ev _ (fun a=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp a)))))
      (Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩)
    rw [eq,one_mul] at p
    obtain ⟨k,hk⟩:=e.surjective (e j+r)
    have kj:k≠j:=by
      intro a
      rw [a] at hk
      exact ne (add_left_cancel (hk.symm.trans (add_zero (e j)).symm))
    have mono (a b:Fin 4) (ab:a≤b):H (e a)≤H (e b) := by
      fin_cases a <;> fin_cases b
      all_goals
        first
        | exact le_rfl
        | exact ord.1
        | exact ord.2.1
        | exact ord.2.2
        | exact ord.1.trans ord.2.1
        | exact ord.2.1.trans ord.2.2
        | exact ord.1.trans (ord.2.1.trans ord.2.2)
        | exfalso; revert ab; decide
    have l:H (e (if j=0 then 1 else 0))≤H (e k):=by
      apply mono
      split <;> rename_i h
      · have neq:k≠0:=fun p=>kj (p.trans h.symm)
        exact (by decide : ∀ k:Fin 4,k≠0→1≤k) k neq
      · exact Fin.zero_le _
    have ih:((H (e (if j=0 then 1 else 0))).val:ℤ)≤((H (e k)).val:ℤ):=Int.ofNat_le.mpr l
    rw [h,h,hk] at ih
    rw [h]
    exact ih.trans (p.trans lower)
  · rw [if_neg m,zero_mul]
    exact product_nonneg hd ev c a on

theorem height_at (A:Model) (J:ChartMatches M A)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤44)
    (selected:∀ i:Point,(∃ r:Word 2,D.ht (M.coord (point i)) r=4)→A.chosen.isSome=true)
    (hit:∀ i:Point,A.chosen=some i→∃ r:Word 2,D.ht (M.coord (point i)) r=4) :
    ∀ i:Point,∃ (H:Word 2→Fin 5) (e:Fin 4≃Word 2),
      (∀ r,((H r).val:ℤ)=D.ht (M.coord (point i)) r) ∧
      (sortedQuad H e∈cuts ∧ admitsQuad A i (sortedQuad H e)=true) := by
  intro i
  let z:=M.coord (point i)
  have nz:z≠0:=M.coord.map_ne_zero_iff.mpr (point_ne i)
  have mass : (A.height i:ℤ)=D.layerMass z:=(J.height 0 i).trans (M.off _ (point_ne i)).symm
  have val : ((D.qBase z).val:ℤ)=(if A.q i then 1 else 0):=by
    rw [←J.q]
    cases A.q i <;> decide
  have nv (r:Word 2):D.word z r≠0:=fun h=>nz (congrArg Prod.fst (D.coords.map_eq_zero_iff.mp h))
  choose H hH using fun r=>D.height_fin hk hd ev (by omega) top z r (nv r)
  obtain ⟨e,sorted⟩:=local_order H
  let t:=sortedQuad H e
  have E:t.sum=A.height i:=by
    rw [quad_sum]
    exact_mod_cast (show (∑ r:Word 2,((H r).val:ℤ))=(A.height i:ℤ) from by
      simpa only [hH,layerMass] using mass.symm)
  have hmass:=D.heights_plane hk ev (by omega) z
  change 2*D.layerMass z=_ at hmass
  refine ⟨H,e,hH,cut_mem t sorted.1 sorted.2.1 sorted.2.2,?_⟩
  unfold admitsQuad
  apply decide_eq_true
  refine ⟨E,?_,?_,?_,?_,?_,?_,?_⟩
  · intro last
    have x4:D.ht z (e 3)=4:=(hH _).symm.trans (by exact_mod_cast last)
    have eq:=D.ht_point hk ev (by omega) z (e 3)
    rw [x4] at eq
    have c:=top (D.word z (e 3))
    change wt (D.word z (e 3)).val≤44 at c
    have q1:(D.qBase z).val=1:=by
      have n: (D.qBase z).val≤1:=Nat.le_of_lt_succ (D.qBase z).val_lt
      have cap42:wt (D.word z (e 3)).val≤42:=D.large_cap42 hk hd ev hf hi br hr empty
        (by rw [J.marks]; have t:=J.two; tauto) top _
      omega
    refine ⟨?_,selected i ⟨e 3,x4⟩⟩
    rw [q1,Nat.cast_one] at val
    cases w:A.q i <;> simp [w] at val ⊢
  · intro k
    obtain ⟨r,hr4⟩:=hit i k
    obtain ⟨l,rfl⟩:=e.surjective r
    have f:H (e l)≤H (e 3):=by
      fin_cases l
      · exact sorted.1.trans (sorted.2.1.trans sorted.2.2)
      · exact sorted.2.1.trans sorted.2.2
      · exact sorted.2.2
      · exact le_rfl
    have a:=hH (e l)
    rw [hr4] at a
    have b := (H (e 3)).isLt
    change (H (e 3)).val=4
    change (H (e l)).val≤(H (e 3)).val at f
    omega
  · rintro ⟨p,h⟩
    have q0:D.qBase z=1:=(J.q i).symm ▸ (by simp [p])
    rw [q0,ZMod.val_one,←mass, J.marks] at hmass
    obtain ⟨u,u0⟩:=D.high_nonsingular_zero hk hd ev hi hr br empty z q0 (by
      rcases J.two with m|m <;> rw [m] at h hmass <;> omega)
    obtain ⟨l,rfl⟩:=e.surjective u
    have le:H (e 0)≤H (e l):=by
      fin_cases l
      · exact le_rfl
      · exact sorted.1
      · exact sorted.1.trans sorted.2.1
      · exact sorted.1.trans (sorted.2.1.trans sorted.2.2)
    have E:=hH (e l)
    rw [u0] at E
    change (H (e 0)).val≤(H (e l)).val at le
    change (H (e 0)).val=0
    omega
  · exact rootTop_bound M A J hk hd ev hf hi br hr empty i H e hH sorted 0
  · exact rootTop_bound M A J hk hd ev hf hi br hr empty i H e hH sorted 1
  · exact rootTop_bound M A J hk hd ev hf hi br hr empty i H e hH sorted 2
  · exact rootTop_bound M A J hk hd ev hf hi br hr empty i H e hH sorted 3
end Binary57.LocalPrices.JointCheck
