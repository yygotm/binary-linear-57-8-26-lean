import Binary57.SevenClique
namespace Binary57.Marks
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
variable {C:BinaryCode 57}

private theorem quadratic_clique (ev:∀ x:C,2∣wt x.val) (l:C →ₗ[F] F) (v:Fin 7→C)
    (zero:∀ i,halfBit (v i).val+l (v i)=0)
    (off:∀ i j,i≠j → polarMap C (v j) (v i)=1) :
    halfBit (∑ i,v i).val+l (∑ i,v i)=1 := by
  let Q (x:C) := halfBit x.val+l x
  have plus (x y:C) : Q (x+y)=Q x+Q y+polarMap C y x := by
    simp only [Q,halfBit_add ev,map_add]; change _= _+dot x.val y.val; abel
  have sum (s:Finset (Fin 7)) : Q (∑ i∈s,v i)=(s.card.choose 2:F) := by
    induction s using Finset.induction_on with
    | empty => simp [Q,halfBit]
    | insert i s ni ih =>
      rw [Finset.sum_insert ni,plus,show Q (v i)=0 from zero i,zero_add,ih,Finset.card_insert_of_notMem ni]
      have p : polarMap C (∑ j∈s,v j) (v i)=(s.card:F) := by
        rw [map_sum,LinearMap.sum_apply]; calc
          ∑ j∈s,polarMap C (v j) (v i)=∑ _j∈s,(1:F) := Finset.sum_congr rfl (fun j hj => off i j (fun eq => ni (eq.symm ▸ hj)))
          _=_ := by simp
      rw [p,Nat.choose_succ_succ',Nat.cast_add,Nat.choose_one_right]; abel
  have h:=sum Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,show (7:ℕ).choose 2=21 by decide,show ((21:ℕ):F)=1 by decide] at h
  exact h

 

theorem no_seven_neighbors (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (l:C →ₗ[F] F) (c:C) (nz:c≠0) (qc:halfBit c.val+l c=0)
    (v:Fin 7→C) (qv:∀ i,halfBit (v i).val+l (v i)=0) (perp:∀ i,polarMap C c (v i)=0)
    (off:∀ i j,i≠j → polarMap C (v j) (v i)=1) : False := by
  have h := quadratic_clique ev l v qv off
  rcases seven_sum hk ev hr c nz v perp off with z|z
  · rw [z] at h; simp [halfBit] at h
  · rw [z,qc] at h; exact zero_ne_one h

 

theorem no_seven_edges (hk:rank C=8) (ev:∀ x:C,2∣wt x.val) (hr:Module.finrank F (radical C)=0)
    (l:C →ₗ[F] F) (s:C) (nz:s≠0) (ls:l s=0)
    (v:Fin 7→C) (lv:∀ i,l (v i)=1) (perp:∀ i,polarMap C s (v i)=0)
    (off:∀ i j,i≠j → polarMap C (v j) (v i)=1) : False := by
  have h : l (∑ i,v i)=1 := by rw [map_sum]; simp only [lv,Finset.sum_const,Finset.card_univ,Fintype.card_fin]; decide
  rcases seven_sum hk ev hr s nz v perp off with z|z
  · rw [z,map_zero] at h; exact zero_ne_one h
  · rw [z,ls] at h; exact zero_ne_one h
end Binary57.Marks
