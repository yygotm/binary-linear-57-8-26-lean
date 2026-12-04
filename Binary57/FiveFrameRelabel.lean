import Binary57.FiveFrameEdges
import Binary57.EvenFiveCoordinates
namespace Binary57.FiveFrame
open Binary58 BinaryBasics CodeArithmetic Isotropic Chart.SevenEval
open scoped Classical BigOperators 
set_option maxRecDepth 8192
set_option maxHeartbeats 1650000

theorem relabel_four (i j a b:Fin 5)
    (ij:i≠j) (ab:a≠b) (ai:a≠i) (aj:a≠j) (bi:b≠i) (bj:b≠j) :
    ∃ e:Equiv.Perm (Fin 5),e 0=i ∧ e 1=j ∧ e 2=a ∧ e 3=b := by
  let S:Finset (Fin 5):={i,j,a,b}
  have sz:S.card=4:=by
    have pi:i∉({j,a,b}:Finset (Fin 5)):=by simp [ij,ai.symm,bi.symm]
    have pj:j∉({a,b}:Finset (Fin 5)):=by simp [aj.symm,bj.symm]
    unfold S
    rw [Finset.card_insert_of_notMem pi,Finset.card_insert_of_notMem pj,Finset.card_pair ab]
  have rem:(Finset.univ\S).Nonempty:=by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),sz,Finset.card_univ,Fintype.card_fin]
    decide
  obtain ⟨r,hr⟩:=rem
  have notR:r∉S:=(Finset.mem_sdiff.mp hr).2
  have ri:r≠i:=fun e=>notR (by simp [S,e])
  have rj:r≠j:=fun e=>notR (by simp [S,e])
  have ra:r≠a:=fun e=>notR (by simp [S,e])
  have rb:r≠b:=fun e=>notR (by simp [S,e])
  let f:Fin 5→Fin 5:=![i,j,a,b,r]
  have inject:Function.Injective f:=by
    intro x y ex
    fin_cases x <;> fin_cases y
    all_goals
      first
      | rfl
      | simp [f] at ex
        exact False.elim (by
          first
          | exact ij ex | exact ij ex.symm | exact ab ex | exact ab ex.symm
          | exact ai ex | exact ai ex.symm | exact aj ex | exact aj ex.symm
          | exact bi ex | exact bi ex.symm | exact bj ex | exact bj ex.symm
          | exact ri ex | exact ri ex.symm | exact rj ex | exact rj ex.symm
          | exact ra ex | exact ra ex.symm | exact rb ex | exact rb ex.symm)
  exact ⟨Equiv.ofBijective f ⟨inject,Finite.surjective_of_injective inject⟩,rfl,rfl,rfl,rfl⟩

def rename (e:Equiv.Perm (Fin 5)):Word 5≃ₗ[F] Word 5 where
  toFun x j:=x (e.symm j)
  invFun x j:=x (e j)
  left_inv x:=funext (fun j=>congrArg x (e.symm_apply_apply j))
  right_inv x:=funext (fun j=>congrArg x (e.apply_symm_apply j))
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

theorem rename_eval (e:Equiv.Perm (Fin 5)) (x:Word 5) (i:Fin 5):rename e x i=x (e.symm i):=rfl

theorem rename_unit (e:Equiv.Perm (Fin 5)) (i:Fin 5):rename e (unit 5 i)=unit 5 (e i):=by
  funext j
  rw [rename_eval]
  simp only [unit,Pi.single_apply,e.symm_apply_eq]

theorem rename_one (e:Equiv.Perm (Fin 5)):rename e 1=1:=rfl

theorem rename_fat (e:Equiv.Perm (Fin 5)) (i:Fin 5):rename e (fat i)=fat (e i):=by
  rw [fat,fat,map_add,rename_one,rename_unit]
theorem rename_edge (e:Equiv.Perm (Fin 5)) (i j:Fin 5):rename e (edge i j)=edge (e i) (e j):=by
  rw [edge,edge,map_add,rename_unit,rename_unit]

def normalFrame : Finset (Word 5) := {fat 0,fat 1,edge 0 2,edge 1 3,edge 2 3}

theorem normalize_frame (S:Finset (Word 5)) (card:S.card=5)
    (sum:(∑ x∈S,x)=0) (even:∀ x∈S,2∣wt x) (nz:∀ x∈S,x≠0)
    (fours:(S.filter (fun x=>wt x=4)).card=2) :
    ∃ e:Equiv.Perm (Fin 5),normalFrame.image (rename e)=S := by
  obtain ⟨i,j,a,b,⟨ij,ab,ai,aj,bi,bj⟩,law⟩:=frame_edges S card sum even nz fours
  obtain ⟨e,e0,e1,e2,e3⟩:=relabel_four i j a b ij ab ai aj bi bj
  refine ⟨e,?_⟩
  simp only [normalFrame,Finset.image_insert,Finset.image_singleton,rename_fat,rename_edge,e0,e1,e2,e3,law]

end Binary57.FiveFrame
