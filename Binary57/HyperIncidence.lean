import Binary57.HyperPlanes
namespace Binary57.HyperPlanes
open Binary58 BinaryBasics CodeArithmetic Chart Symplectic Cost
open scoped BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def planeList : Array (List (Fin 30)) := #[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29],[0,1,2,3,4,5],[6,7,8,9,10,11],[],[0,1,6,7,12,13],[0,1,14,15,16,17],[6,7,18,19,20,21],[],[2,3,8,9,22,23],[2,3,18,19,24,25],[8,9,14,15,26,27],[],[],[],[],[14,15,18,19,28,29],[0,2,6,8,14,18],[0,2,12,16,22,24],[6,8,13,20,23,26],[],[0,4,6,10,16,20],[0,4,12,14,27,28],[6,10,13,18,25,29],[],[2,5,8,11,24,26],[2,5,18,21,22,29],[8,11,14,17,23,28],[],[],[],[],[14,17,18,21,25,27],[1,3,7,9,15,19],[1,3,13,17,23,25],[7,9,12,21,22,27],[],[1,5,7,11,17,21],[1,5,13,15,26,29],[7,11,12,19,24,28],[],[3,4,9,10,25,27],[3,4,19,20,23,28],[9,10,15,16,22,29],[],[],[],[],[15,16,19,20,24,26],[],[],[],[12,13,22,23,28,29],[],[],[],[12,13,24,25,26,27],[],[],[],[16,17,20,21,22,23],[4,5,10,11,28,29],[4,5,20,21,26,27],[10,11,16,17,24,25],[]]
def pencils (x:Fin 64) := (planeList[x.val]!).toFinset
def pencil (x:Word 6) := pencils (cube6.symm x)
theorem all_planes (i:Fin 30) : planeOK i := by fin_cases i <;> decide +kernel
theorem incidence_sound : ∀ x:Fin 64,∀ i:Fin 30,i∈pencils x → hits i x=true := by decide +kernel
theorem six_at : ∀ x:Fin 64,(unpack x.val:Word 6)≠0 → planeModel false (unpack x.val)=0 → (pencils x).card=6 := by decide +kernel

theorem plane_inj (i:Fin 30) : Function.Injective (gen i) := by
  apply LinearMap.ker_eq_bot.mp; apply LinearMap.ker_eq_bot'.mpr; intro x hx
  rw [gen_eq] at hx; exact ((all_planes i).1 x).2 hx
theorem plane_singular (i:Fin 30) (u:Word 3) : planeModel false (gen i u)=0 := by
  rw [gen_eq]; exact ((all_planes i).1 u).1

theorem size_six (x:Word 6) (nz:x≠0) (z:planeModel false x=0) : (pencil x).card=6 := by
  obtain ⟨p,rfl⟩:=cube6.surjective x; unfold pencil; rw [cube6.symm_apply_apply]; exact six_at p nz z

theorem row_perp (i:Fin 30) (z:Word 6) (m:i∈pencil z) (j:Fin 3) : stdPair 3 0 (row i j) z=0 := by
  obtain ⟨p,rfl⟩:=cube6.surjective z
  unfold pencil at m; rw [cube6.symm_apply_apply] at m
  exact (all_planes i).2 p (incidence_sound p i m) j

theorem plane_perp (i:Fin 30) (z:Word 6) (m:i∈pencil z) (u:Word 3) : stdPair 3 0 (gen i u) z=0 := by
  let sw : Word 6 := ![z 1,z 0,z 3,z 2,z 5,z 4]
  have same (x:Word 6) : stdPair 3 0 x z=Binary60.dotLin sw x := by
    rw [std6_eval]; change _=∑ j:Fin 6,x j*sw j
    simp [Fin.sum_univ_succ,sw]; ring
  rw [same,gen_eq,rawGen,map_sum]; apply Finset.sum_eq_zero; intro j _
  rw [map_smul,←same,row_perp i z m,smul_zero]
end Binary57.HyperPlanes
