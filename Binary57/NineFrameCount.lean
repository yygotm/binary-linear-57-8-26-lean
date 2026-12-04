import Binary57.NineFrameType
import Binary57.NineSupportThree
import Binary57.NineOutsideSupport
import Binary57.MarkedAt
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem nine_frame_count (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (hf:full C) (hi:Function.Injective (column C))
    (br:delta C=112) (hr:Module.finrank F (radical C)=2) (m:D.nConst=9)
    (top:∀ x:C,wt x.val≤44) (many:3≤(nonsing C).card) :
    D.frameSites.card=7 ∧ (D.frameSites.filter (fun x=>D.qBase x=0)).card=2 ∧
    (∑ x∈D.frameSites,D.aConst x)≤40+2*(nonsing C).card := by
  have eight:D.goodSupport.card=8:=by
    by_cases h:(nonsing C).card=3
    · exact D.nine_support_eight_three hk hd ev hf hi br hr m top h
    · exact D.nine_support_eight_large hk hd ev hf hi br hr m top (by omega)
  have card:=D.frame_sites_card eight
  let e:Fin 7≃D.frameSites:=(Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans card)).symm
  let z (i:Fin 7):Word 6:=(e i).val
  let T:=D.evalPoints z
  obtain ⟨fr,high⟩:=D.frame_dot ev hr eight e
  obtain ⟨u,two,quad⟩:=D.frame_type hk ev br hr eight e
  have nsData:=D.nsSites_structure hk hd ev hf hi br hr m top
  have nsSub:D.nsSites⊆D.frameSites:=by
    intro x mx
    have q:=nsData.2.1 x mx
    have nx:x≠0:=by intro a; rw [a] at q; simp [qBase,halfBit] at q
    exact Finset.mem_erase.mpr ⟨nx,nsData.1 mx⟩
  let N:=D.frameSites.filter (fun x=>D.qBase x=1)
  let S:=D.frameSites.filter (fun x=>D.qBase x=0)
  have nN:(nonsing C).card≤N.card:=by
    rw [←D.nsSites_card hi]
    exact Finset.card_le_card (fun x mx=>Finset.mem_filter.mpr ⟨nsSub mx,nsData.2.1 x mx⟩)
  have sd:S.card=wt (T u):=by
    have c: (∑ i:Fin 7,if D.qBase (z i)=0 then (1:ℕ) else 0)=S.card:=by
      have eq:=Equiv.sum_comp e (fun x:D.frameSites=>if D.qBase x.val=0 then (1:ℕ) else 0)
      change (∑ i:Fin 7,if D.qBase (z i)=0 then (1:ℕ) else 0)=_ at eq
      rw [eq]
      rw [show S.card=(∑ x∈D.frameSites,if D.qBase x=0 then (1:ℕ) else 0) from Finset.card_filter _ _]
      exact Finset.sum_coe_sort D.frameSites (fun x=>if D.qBase x=0 then (1:ℕ) else 0)
    rw [←c,wt,norm_eq_sum]
    apply Finset.sum_congr rfl; intro i mi
    have p:D.qBase (z i)=0 ↔ T u i=1:=quad i
    rcases Binary60.Low.bitCases (T u i) with b|b
    · have n:D.qBase (z i)≠0:=fun x=>zero_ne_one (b.symm.trans (p.mp x))
      simp [n,b]
    · rw [if_pos (p.mpr b),b]; decide
  have parts:S.card+N.card=7:=by
    have eq:N=D.frameSites.filter (fun x=>¬D.qBase x=0):=by
      ext x
      simp only [N,Finset.mem_filter]
      exact and_congr_right (fun _=>(by decide : ∀ a:F,a=1 ↔ ¬a=0) _)
    rw [eq,Finset.card_filter_add_card_filter_not,card]
  have s2:S.card=2:=by
    change wt (T u)=2 ∨ wt (T u)=6 at two
    omega
  refine ⟨card,s2,?_⟩
  have permute (f:Word 6→ℕ):(∑ x∈D.frameSites,f x)=∑ i:Fin 7,f (z i):=by
    have eq:=Equiv.sum_comp e (fun x:D.frameSites=>f x.val)
    rw [Finset.sum_coe_sort] at eq
    exact eq.symm
  have mp (i:Fin 9):wt (T (D.markedAt m i))=∑ a:Fin 7,(D.siteEval m (z a) i).val:=by
    unfold wt; rw [norm_eq_sum]
    apply Finset.sum_congr rfl; intro a ma
    change (D.quotientPair (z a) (D.markedAt m i)).val=_
    rw [D.markedAt_eval m hr]
    exact congrArg ZMod.val (dot_comm _ _)
  have sumEval:(∑ x∈D.frameSites,D.aConst x)=∑ i:Fin 9,wt (T (D.markedAt m i)):=by
    rw [permute]
    simp only [←D.site_weight m,wt,norm_eq_sum] 
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i mi
    change (∑ a:Fin 7,(D.siteEval m (z a) i).val)=∑ j:Fin 7,(T (D.markedAt m i) j).val
    simpa only [wt,norm_eq_sum] using (mp i).symm
  let markedIn := Finset.univ.filter (fun i:Fin 9=>D.markedAt m i∈D.frameSites)
  have markedInCard:markedIn.card≤(nonsing C).card+2:=by
    apply le_trans (Finset.card_le_card_of_injOn (f:=D.markedAt m)
      (t:=D.nsSites ∪ S) ?_ (D.markedAt_inj m hi hr).injOn)
      ((Finset.card_union_le _ _).trans_eq (by rw [D.nsSites_card hi,s2]))
    intro i t
    have mem:(D.markedAt m i)∈D.frameSites:=(Finset.mem_filter.mp t).2
    rcases Binary60.Low.bitCases (D.qBase (D.markedAt m i)) with g|g
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,g⟩)
    · apply Finset.mem_union_left _
      let ij := (D.siteIndex m i).val
      have sel:ij∈selected C:=by rw [marked_group D hr]; exact (D.siteIndex m i).property
      have hq:=D.q_descends hk ev (by omega : delta C≠128) (D.coords.symm (rep C ij)).1 (D.coords.symm (rep C ij)).2
      rw [show D.word (D.coords.symm (rep C ij)).1 (D.coords.symm (rep C ij)).2=rep C ij from D.coords.apply_symm_apply _] at hq
      have eq:halfBit (rep C ij).val=1:=hq.trans g
      exact Finset.mem_image.mpr ⟨ij,Finset.mem_filter.mpr ⟨sel,eq⟩,rfl⟩
  have bound : ∀ i:Fin 9,wt (T (D.markedAt m i))≤4+2*(if i∈markedIn then 1 else 0) := by
    intro i
    obtain ⟨_,onto,_⟩:=D.frame_eval ev hr eight e
    have t:T (D.markedAt m i)∈T.range:=⟨_,rfl⟩
    change T.range=(Binary60.dotLin (fun _=>1 : Word 7)).ker at onto
    rw [onto,LinearMap.mem_ker] at t
    have lim:wt (T (D.markedAt m i))≤4 ∨ wt (T (D.markedAt m i))=6:=
      (by decide +kernel : ∀ x:Word 7,dot x (fun _=>1)=0→wt x≤4 ∨ wt x=6) _ t
    rcases lim with lo|six
    · exact lo.trans (Nat.le_add_right _ _)
    · have j:i∈markedIn:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,high _ six⟩
      simp [j,six]
  rw [sumEval]
  have b:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bound i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at b
  have c:(∑ i:Fin 9,if i∈markedIn then (1:ℕ) else 0)=markedIn.card:=by simp
  rw [c] at b
  omega
end Binary57.Chart
