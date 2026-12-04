import Binary57.HyperIncidence
import Binary57.PlaneMarks
namespace Binary57.Chart.PlaneMap
open Binary58 BinaryBasics CodeArithmetic Marks Symplectic HyperPlanes
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 550000
variable {C:BinaryCode 57} {D:Chart C 6 2} (A:PlaneMap D false)
noncomputable def sites (i:Fin 30) := (selected C).filter (fun p => i∈pencil (A.point p))
noncomputable def singSites (C:BinaryCode 57) := (selected C).filter (fun p=>halfBit (rep C p).val=0)

theorem singular_min (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val) (x:C)
    (ne:x.val≠0) (q:halfBit x.val=0) : 28≤wt x.val := by
  have d:=hd x.val x.property ne
  have dv:2∣wt x.val/2 := (ZMod.natCast_eq_zero_iff _ 2).mp q
  have w:=ev x; change 26≤wt x.val at d; omega

theorem per_plane_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (branch:delta C=144) (i:Fin 30) : (A.sites i).card≤2 := by
  let J:=A.e.toLinearMap.comp (gen i)
  let f:=C.subtype.comp (D.coords.toLinearMap.comp (J.prodMap (LinearMap.id : Word 2 →ₗ[F] Word 2)))
  have atp (x:Word 3×Word 2) : f x=(A.word (gen i x.1) x.2).val:=rfl
  have inj:Function.Injective f := by
    intro x y eq
    have h := D.coords.injective (Subtype.ext eq : D.coords (A.e (gen i x.1),x.2)=D.coords (A.e (gen i y.1),y.2))
    exact Prod.ext (plane_inj i (A.e.injective (congrArg Prod.fst h))) (congrArg (fun t:Word 6×Word 2=>t.2) h)
  have dim : rank f.range=5 := (LinearMap.finrank_range_of_inj inj).trans (by rw [Module.finrank_prod,Module.finrank_fin_fun,Module.finrank_fin_fun])
  have dist:HasMinDistanceAtLeast f.range 28 := by
    rintro _ ⟨x,rfl⟩ ne
    exact singular_min hd ev (A.word (gen i x.1) x.2) ne ((A.word_value hk ev (by omega) _ _).trans (plane_singular i x.1))
  have off:=effective_away (C:=f.range) (A.sites i) (by
    rintro ⟨_,x,rfl⟩ p hp
    obtain ⟨m,h⟩:=Finset.mem_filter.mp hp
    change (A.word (gen i x.1) x.2).val p=0
    rw [A.evaluate ev p (Finset.mem_filter.mp m).2]
    exact plane_perp i _ h _)
  have g0:=griesmer f.range 28 dist
  change g (rank f.range) 28≤_ at g0
  rw [dim,show g 5 28=55 by decide] at g0; omega

include A in
theorem total_singular_cap (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26) (ev:∀ x:C,2∣wt x.val)
    (hf:full C) (branch:delta C=144) : (singSites C).card≤10 := by
  let P:=singSites C
  have hits (p:Fin 57) (m:p∈P) : (pencil (A.point p)).card=6 := by
    have a:=Finset.mem_filter.mp m
    exact size_six _ (A.point_nonzero ev hf _ (Finset.mem_filter.mp a.1).2) ((A.rep_value hk ev (by omega) p).symm.trans a.2)
  have byplane (i:Fin 30) : (P.filter (fun p=>i∈pencil (A.point p))).card≤2 := by
    refine le_trans ?_ (A.per_plane_cap hk hd ev branch i); apply Finset.card_le_card
    intro p m; obtain ⟨b,h⟩:=Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp b).1,h⟩
  have s:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>byplane i)
  simp only [Finset.card_filter,Finset.sum_comm (s:=Finset.univ) (t:=P)] at s
  have cnt (p:Fin 57) (m:p∈P) : (∑ i:Fin 30,if i∈pencil (A.point p) then 1 else 0)=6 := by simpa using hits p m
  rw [Finset.sum_congr rfl cnt] at s
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at s
  change P.card*6≤30*2 at s
  change P.card≤10; omega
end Binary57.Chart.PlaneMap
