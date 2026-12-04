import Binary57.FiveSevenFrequencies
import Binary57.FiveSingularLift
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
variable {C:BinaryCode 57} (D:Chart C 6 2)

theorem nonsingular_unit (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (m:D.nConst=5) (y:Word 6)
    (unit:wt (D.siteEval m y)=1) : D.qBase y=1 := by
  have ne:y≠0 := by rintro rfl; rw [map_zero] at unit; simp [wt] at unit
  rw [D.site_weight] at unit
  have floor:=D.fibre_floor hk hd ev ub y ne
  rcases Binary60.Low.bitCases (D.qBase y) with q|q
  · rw [m,unit,q,ZMod.val_zero] at floor; omega
  · exact q

 
theorem five_full_sum (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (br:delta C=112) (hr:Module.finrank F (radical C)=2)
    (m:D.nConst=5) (onto:Function.Surjective (D.siteEval m)) :
    D.markSum≠0 ∧ D.markSum∈D.constantMap.ker ∧ D.qBase D.markSum=1 := by
  let e:=D.siteEval m
  have size:Module.finrank F e.ker=1 := by
    have r:=e.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr onto,finrank_top,Module.finrank_fin_fun,Module.finrank_fin_fun] at r
    omega
  obtain ⟨z,hz,ne⟩ : ∃ z:Word 6,z∈e.ker ∧ z≠0 := by
    by_contra! no
    have bot:e.ker=⊥ := by
      apply le_antisymm _ bot_le; intro x mx
      exact (Submodule.mem_bot F).mpr (no _ mx)
    rw [bot,finrank_bot] at size; omega
  have qz:=D.kernel_anisotropic hk hd ev (by omega) m z (D.site_kernel m ▸ hz) ne
  have unit (i:Fin 5) : wt (Isotropic.unit 5 i)=1 := (by decide : ∀ i:Fin 5,wt (Isotropic.unit 5 i)=1) i
  have pair (y:Word 6) (i:Fin 5) (hi:e y=Isotropic.unit 5 i) :
      D.quotientPair z y=1 := by
    have hy:wt (e y)=1:=hi ▸ unit i
    have hzy:e (z+y)=Isotropic.unit 5 i := by rw [map_add,show e z=0 from hz,zero_add,hi]
    have hy':wt (e (z+y))=1:=hzy ▸ unit i
    have u:=D.nonsingular_unit hk hd ev (by omega) m y hy
    have v:=D.nonsingular_unit hk hd ev (by omega) m (z+y) hy'
    rw [add_comm z y,D.base_add ev,u,qz] at v
    rw [show (1:F)+1=0 by decide,zero_add] at v
    exact v
  let l:=D.quotientPair z+D.quotientPair D.markSum
  have ke : e.ker=Submodule.span F {z} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr fun x hx=>by obtain rfl:=Set.mem_singleton_iff.mp hx; exact hz
    · rw [finrank_span_singleton ne,size]
  have zero (y:Word 6) (hy:e y=0) : l y=0 := by
    have my:y∈e.ker:=hy; rw [ke,Submodule.mem_span_singleton] at my
    obtain ⟨b,rfl⟩:=my
    have ort:D.quotientPair z z=0:=Symplectic.alternating ev (D.word z 0)
    have mz:D.quotientPair D.markSum z=0:=by
      rw [←D.eval_parity hr,←D.site_weight m,show e z=0 from hz]; simp [wt]
    change l (b • z)=0; rw [map_smul,show l z=D.quotientPair z z+D.quotientPair D.markSum z from rfl,ort,mz,add_zero,smul_zero]
  have all (y:Word 6): l y=0 := by
    choose v hv using (fun i:Fin 5=>onto (Isotropic.unit 5 i))
    let u:=∑ i:Fin 5,(e y i) • v i
    have eu:e u=e y := by
      have hv' (i:Fin 5):e (v i)=Isotropic.unit 5 i:=hv i
      unfold u; simp only [map_sum,map_smul,hv']
      exact Isotropic.decompose (e y)
    have lu:l u=0 := by
      unfold u; simp only [map_sum,map_smul]
      apply Finset.sum_eq_zero
      intro i _
      change e y i • (D.quotientPair z (v i)+D.quotientPair D.markSum (v i))=0
      rw [pair _ i (hv i),←D.eval_parity hr,←D.site_weight m,show D.siteEval m (v i)=_ from hv i,unit]
      rw [Nat.cast_one,show (1:F)+(1:F)=0 by decide,smul_zero]
    have p:=zero (y-u) (by rw [map_sub,eu,sub_self])
    rwa [map_sub,lu,sub_zero] at p
  have equal:D.markSum=z := by
    apply D.quotientPair_inj hr; apply LinearMap.ext; intro x
    have h:=all x
    change D.quotientPair z x+D.quotientPair D.markSum x=0 at h
    exact ((by decide : ∀ a b:F,a+b=0→b=a) (D.quotientPair z x) (D.quotientPair D.markSum x) h)
  rw [equal]; exact ⟨ne,D.site_kernel m ▸ hz,qz⟩
end Binary57.Chart
