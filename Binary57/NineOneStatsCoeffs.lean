import Binary57.NineOneSpectralAlgebra
import Binary58.Global
namespace Binary57.NineOneAggregate
open Binary58 BinaryBasics CodeArithmetic
open scoped BigOperators
set_option maxRecDepth 8192

def oddWeight (q:F) (t:ℤ):ℤ:=if 1-t%2=q.val then (t/2)%2 else 0
def threeWeight (q:F) (t:ℤ):ℤ:=if 1-t%2=q.val ∧ t/2=3 then 1 else 0
def totalWeight (q:F) (t:ℤ):ℤ:=if 1-t%2=q.val then t/2 else 0

theorem oddWeight0 (a:Fin 9→ℤ):
    (∑ i:Fin 9,a i*oddWeight 0 i.val)=a 3+a 7 := by
  norm_num [Fin.sum_univ_succ,oddWeight,ZMod.val_zero,Fin.val_succ]
  all_goals ring
theorem oddWeight1 (a:Fin 9→ℤ):
    (∑ i:Fin 9,a i*oddWeight 1 i.val)=a 2+a 6 := by
  norm_num [Fin.sum_univ_succ,oddWeight,ZMod.val_one,Fin.val_succ]
  all_goals ring
theorem threeWeight0 (a:Fin 9→ℤ):
    (∑ i:Fin 9,a i*threeWeight 0 i.val)=a 7 := by
  norm_num [Fin.sum_univ_succ,threeWeight,ZMod.val_zero,Fin.val_succ]
theorem threeWeight1 (a:Fin 9→ℤ):
    (∑ i:Fin 9,a i*threeWeight 1 i.val)=a 6 := by
  norm_num [Fin.sum_univ_succ,threeWeight,ZMod.val_one,Fin.val_succ]
theorem totalWeight0 (a:Fin 9→ℤ):
    (∑ i:Fin 9,a i*totalWeight 0 i.val)=a 3+2*a 5+3*a 7 := by
  norm_num [Fin.sum_univ_succ,totalWeight,ZMod.val_zero,Fin.val_succ]
  all_goals ring
theorem totalWeight1 (a:Fin 9→ℤ):
    (∑ i:Fin 9,a i*totalWeight 1 i.val)=a 2+2*a 4+3*a 6+4*a 8 := by
  norm_num [Fin.sum_univ_succ,totalWeight,ZMod.val_one,Fin.val_succ]
  all_goals ring
theorem oddCount_sum (a:Fin 9→ℤ):
    (∑ i:Fin 9,a i*((i.val:ℤ)%2))=a 1+a 3+a 5+a 7 := by
  norm_num [Fin.sum_univ_succ,Fin.val_succ]
  all_goals ring
theorem full_hist_sum (a:Fin 9→ℤ):
    (∑ i:Fin 9,a i)=(a 0+a 2+a 4+a 6+a 8)+(a 1+a 3+a 5+a 7) := by
  norm_num [Fin.sum_univ_succ,Fin.val_succ]
  all_goals ring

end Binary57.NineOneAggregate
