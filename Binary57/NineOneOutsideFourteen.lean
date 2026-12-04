import Binary57.NineOneSharpPair
namespace Binary57.Chart.OneProjection
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1350000

variable {C:BinaryCode 57}

theorem outside_fourteen (ev:∀ x:C,2∣wt x.val) (c:C) (wt42:wt c.val=42)
    (p:Fin 57) (pc:c.val p=0) :
    ∃ A:Fin 14↪Fin 57,∀ x:C,
      (wt (fun i:Fin 14=>x.val (A i)):ℤ)=5+tval x.val+tval (x+c).val-(x.val p).val := by
  let O:Finset (Fin 57):=Finset.univ.filter (fun k=>c.val k=0)
  have o:O.card=15:=by
    have v := Finset.card_filter_add_card_filter_not
      (s:=(Finset.univ:Finset (Fin 57))) (fun k=>c.val k=0)
    change O.card+wt c.val=57 at v
    omega
  have hp:p∈O:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,pc⟩
  let W:=O.erase p
  have size:Fintype.card W=14:=by
    rw [Fintype.card_coe,Finset.card_erase_of_mem hp,o]
  let E:Fin 14≃W:=(Fintype.equivFinOfCardEq size).symm
  let A:Fin 14↪Fin 57:=⟨fun j=>(E j).val,fun j k e=>E.injective (Subtype.ext e)⟩
  refine ⟨A,fun x=>?_⟩
  have P (i:Fin 57): (x.val i).val+((x+c).val i).val=
      (c.val i).val+2*(if c.val i=0 then (x.val i).val else 0) :=
    (by decide : ∀ a b:F,a.val+(a+b).val=b.val+2*(if b=0 then a.val else 0)) _ _
  have ww:=Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _=>P i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←norm_eq_sum,←Finset.sum_filter] at ww
  change wt x.val+wt (x+c).val=wt c.val+2*ones O x at ww
  have ps:ones W x+(x.val p).val=ones O x:=Finset.sum_erase_add _ _ hp
  have rr:(wt (fun i:Fin 14=>x.val (A i)))=ones W x:=by
    rw [wt,norm_eq_sum,ones,←Finset.sum_coe_sort W (fun i=>(x.val i).val)]
    exact Fintype.sum_equiv E _ _ (fun _=>rfl)
  have a:=weight_t (ev x)
  have b:=weight_t (ev (x+c))
  change (wt x.val:ℤ)=26+2*tval x.val at a
  change (wt (x+c).val:ℤ)=26+2*tval (x+c).val at b
  rw [rr]
  omega

end Binary57.Chart.OneProjection
