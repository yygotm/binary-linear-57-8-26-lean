import Binary57.JointFrequency
import Binary57.JointTotalScore
namespace Binary57.LocalPrices.JointCheck
open Binary58 BinaryBasics CodeArithmetic Chart Marks HyperScores
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

variable {C:BinaryCode 57} {D:Chart C 6 2} {v:Word 6→ℤ} (M:MassModel D v)

theorem fit_impossible (A:Model) (J:ChartMatches M A) (cert:Certificate) (ok:check A cert=true)
    (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (hi:Function.Injective (column C)) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅)
    (top:∀ x:C,wt x.val≤44) (b11:11≤Binary60.lines C Finset.univ)
    (S:(Word 5×F)≃ₗ[F] Word 6) (e:F) (T:∀ g:Group,Fit M S e (threeDirections g))
    (bits:∀ g i,((T g).half (point i):F).val=(A.scalar g i).parity)
    (selected:∀ i:Point,(∃ r:Word 2,D.ht (M.coord (point i)) r=4)→A.chosen.isSome=true)
    (hit:∀ i:Point,A.chosen=some i→∃ r:Word 2,D.ht (M.coord (point i)) r=4)
    (sq:∀ i:Point,A.otherSingular i=true ↔
      ∃ k:Point,A.chosen=some k ∧ D.qBase (M.coord (point i)+M.coord (point k))=0) :
    False := by
  choose H E eval sorted using height_at M A J hk hd ev hf hi br hr empty top selected hit
  let u (g:Group) (i:Point):ℕ:=((T g).half (point i)).toNat
  have int_u (g:Group) (i:Point):(u g i:ℤ)=(T g).half (point i):=
    Int.toNat_of_nonneg ((T g).nonnegative _ (point_ne i)).1
  have orient (g:Group) (i:Point):
      (u g i:ℤ)=D.halfMass (M.coord (point i)) (threeDirections g) ∨
      (u g i:ℤ)=v (point i)-D.halfMass (M.coord (point i)) (threeDirections g):=by
    rw [int_u]
    exact (T g).orient _
  have cap (g:Group) (i:Point):u g i≤(A.scalar g i).height:=by
    have h:=((T g).nonnegative (point i) (point_ne i)).2
    rw [←int_u,←J.height g i] at h
    exact_mod_cast h
  have legal (g:Group) (i:Point):(A.scalar g i).admits (u g i):=by
    refine ⟨cap g i,?_,by simp [J.min0],by simpa only [J.min0,add_zero] using cap g i⟩
    rw [←bits,←int_u,Int.cast_natCast,ZMod.val_natCast]
  have comp (i:Point):
      ∃ p:Group≃Group,∀ g,min (u g i) ((A.scalar g i).height-u g i)=
        (sortedQuad (H i) (E i)).groupMin (p g) := by
    obtain ⟨p,r⟩:=all_group_min (H i) (E i)
    refine ⟨p,?_⟩
    intro g
    let b:ℕ:=∑ x:Word 2,if dot (threeDirections g) x=1 then (H i x).val else 0
    have sum:((sortedQuad (H i) (E i)).sum:ℤ)=v (point i):=by
      rw [quad_sum,Nat.cast_sum,←M.off _ (point_ne i)]
      simp only [eval,layerMass]
    have raw:(b:ℤ)=D.halfMass (M.coord (point i)) (threeDirections g):=by
      unfold b halfMass
      simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,eval]
    have len:(A.scalar g i).height=(sortedQuad (H i) (E i)).sum:=by
      exact_mod_cast ((J.height g i).trans sum.symm)
    have kb:b≤(A.scalar g i).height:=by
      have q:=D.half_bounds hd ev _ (M.coord.map_ne_zero_iff.mpr (point_ne i)) (threeDirections g)
      rw [←raw,M.off _ (point_ne i),←J.height g i] at q
      exact_mod_cast q.2
    have rr:min b ((A.scalar g i).height-b)=(sortedQuad (H i) (E i)).groupMin (p g):=by
      rw [len]
      exact r g
    rcases orient g i with z|z
    · rw [←raw] at z
      have eq:u g i=b:=by exact_mod_cast z
      rwa [eq]
    · rw [←raw,←J.height g i,←Nat.cast_sub kb] at z
      have eq:u g i=(A.scalar g i).height-b:=by exact_mod_cast z
      rwa [eq,flip_min _ _ kb]
  apply impossible A cert ok u (fun i=>sortedQuad (H i) (E i)) legal sorted comp
  · exact total_score M A J hk hd ev hf hi br hr empty top b11 hit sq H E eval
  · intro p _
    exact joint_frequency M A J hk ev hi br S e T p
  · exact (joint_budget M A J hk ev hi br u orient).le

end Binary57.LocalPrices.JointCheck
