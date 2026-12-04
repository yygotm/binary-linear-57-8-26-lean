import Binary57.NineZeroTriangleBits
namespace Binary57.NineZero.NineChart
open Binary58 BinaryBasics CodeArithmetic Chart Marks Isotropic WittCoordinates PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2550000

def leftCandidate (one:Bool) (a:F) (t:Fin 3):Space:=
  ((cycle t+(pick one t+a) • axes t,row (axes t)),axes t)

def rightCandidate (one:Bool) (b:F) (t:Fin 3):Space:=
  (((pick one t+b) • axes t,row (axes t)),0)

def tripleCandidate (one:Bool) (a b:F):Finset Space:=
  (Finset.univ.image (fun t:Fin 3=>((axes t,0),0)))∪
    (Finset.univ.image (leftCandidate one a))∪(Finset.univ.image (rightCandidate one b))

namespace TwoTriplesCoordinates

variable {C:BinaryCode 57} {D:Chart C 6 2} {m:D.nConst=9} {H:NineChart D m}
  {small:H.kind=0 ∨ H.kind=1} {G:H.TripleAligned small} (J:TwoTriplesCoordinates G)

theorem triangle_coefficients (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (br:delta C=112)
    (hr:Module.finrank F (radical C)=2) (empty:nonsing C=∅) (hi:Function.Injective (column C)):
    ∃ a b:F, Finset.univ.image J.position=tripleCandidate (decide (H.kind=1)) a b :=by
  let one:Bool:=decide (H.kind=1)
  obtain ⟨pl,el⟩:=J.triangle_chart ev hr false
  obtain ⟨pr,er⟩:=J.triangle_chart ev hr true
  have ll (t:Fin 3):∃ a:F,J.position (left3 (pl t))=
      ((cycle t+a • axes t,row (axes t)),axes t):=J.left_k hk ev br hr empty (pl t) t (el t)
  have rr (t:Fin 3):∃ b:F,J.position (right3 (pr t))=
      ((b • axes t,row (axes t)),0):=J.right_k hk ev br hr empty (pr t) t (er t)
  choose a la using ll
  choose b rb using rr
  have pl0: (∑ t:Fin 3,a t • axes t)=anchor one:=by
    have h:=J.triangle_sum hr false pl
    change (∑ t:Fin 3,J.position (left3 (pl t))).1.1=anchor one at h
    rw [Fin.sum_univ_three,la 0,la 1,la 2] at h
    have sum:cycle 0+cycle 1+cycle 2=0:=by decide
    rw [Fin.sum_univ_three]
    change (cycle 0+a 0 • axes 0)+(cycle 1+a 1 • axes 1)+(cycle 2+a 2 • axes 2)=anchor one at h
    calc
      _=((cycle 0+a 0 • axes 0)+(cycle 1+a 1 • axes 1)+(cycle 2+a 2 • axes 2))-
        (cycle 0+cycle 1+cycle 2):=by abel
      _=anchor one:=by rw [h,sum,sub_zero]
  have pr0: (∑ t:Fin 3,b t • axes t)=anchor one:=by
    have h:=J.triangle_sum hr true pr
    change (∑ t:Fin 3,J.position (right3 (pr t))).1.1=anchor one at h
    rw [Fin.sum_univ_three,rb 0,rb 1,rb 2] at h
    rw [Fin.sum_univ_three]
    exact h
  have al:∀ t,a t=pick one t+a 2:=by
    rw [Fin.sum_univ_three] at pl0
    obtain ⟨e,f,g⟩:=triangle_bits _ _ _ one pl0
    intro t
    fin_cases t <;> assumption
  have bl:∀ t,b t=pick one t+b 2:=by
    rw [Fin.sum_univ_three] at pr0
    obtain ⟨e,f,g⟩:=triangle_bits _ _ _ one pr0
    intro t
    fin_cases t <;> assumption
  have b0 (t:Fin 3):J.position (left3 (pl t))=leftCandidate one (a 2) t:=by
    rw [la,al,leftCandidate]
  have b1 (t:Fin 3):J.position (right3 (pr t))=rightCandidate one (b 2) t:=by
    rw [rb,bl,rightCandidate]
  have bottom : (Finset.univ:Finset (Fin 3)).image (J.position ∘ bottom3)=
      Finset.univ.image (fun t:Fin 3=>(((axes t,0),0):Space)):=by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨k,kn,h⟩:=J.pos_mark_plane t
      obtain ⟨i,e⟩:=all_axes _ kn
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,by rw [e]; exact h.symm⟩
    · have inj:Function.Injective (J.position ∘ bottom3):=(J.pos_inj hi hr).comp (by decide)
      have c:Function.Injective (fun t:Fin 3=>(((axes t,0),0):Space)):=fun x y e=>
        axes_inj (congrArg (fun x:Space=>x.1.1) e)
      rw [Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ c]
  have cover:∀ i:Fin 9,(∃ t:Fin 3,bottom3 t=i) ∨ (∃ t:Fin 3,left3 t=i) ∨
      (∃ t:Fin 3,right3 t=i):=by decide
  refine ⟨a 2,b 2,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
    unfold tripleCandidate
    rcases cover i with ⟨t,rfl⟩|⟨t,rfl⟩|⟨t,rfl⟩
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      rw [←bottom]
      exact Finset.mem_image.mpr ⟨t,Finset.mem_univ _,rfl⟩
    · obtain ⟨t,h⟩:=pl.surjective t
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨t,Finset.mem_univ _,by rw [←b0,h]⟩))
    · obtain ⟨t,h⟩:=pr.surjective t
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,Finset.mem_univ _,by rw [←b1,h]⟩)
  · intro hx
    simp only [tripleCandidate,Finset.mem_union] at hx
    rcases hx with (h|h)|h
    · rw [←bottom] at h
      obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨bottom3 t,Finset.mem_univ _,rfl⟩
    · obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨left3 (pl t),Finset.mem_univ _,b0 t⟩
    · obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_image.mpr ⟨right3 (pr t),Finset.mem_univ _,b1 t⟩

end TwoTriplesCoordinates
end Binary57.NineZero.NineChart
