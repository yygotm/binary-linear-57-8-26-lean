import Binary57.FiveFrameEncode
namespace Binary57.Chart
open Binary58 BinaryBasics CodeArithmetic Marks FiveRankFour ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {C:BinaryCode 57} (D:Chart C 6 2) (m:D.nConst=5)

theorem encoded_q (hk:rank C=8) (hd:HasMinDistanceAtLeast C 26)
    (ev:∀ x:C,2∣wt x.val) (ub:delta C≠128) (hr:Module.finrank F (radical C)=2)
    (empty:nonsing C=∅) (c:Bool) (e:Equiv.Perm (Fin 5)) (J:Word 2≃ₗ[F] D.constantMap.ker)
    (gram:∀ i j,D.quotientPair (D.markedAt m (e i)) (D.markedAt m (e j))=
      FiveAbstractGraph.entry (FiveAbstractGraph.candidate (if c then 0 else 1)) i j) :
    ∀ x,D.qBase (D.frameEncode m e J x)=modelQ c x := by
  let T:=D.frameEncode m e J
  let q' (x:Word 6):F:=D.qBase (T x)
  let P:DualPair (Word 6):=T.dualMap.comp (D.quotientPair.comp T)
  have qa (x y:Word 6):q' (x+y)=q' x+q' y+P x y := by
    change D.qBase (T (x+y))=q' x+q' y+P x y
    rw [map_add,D.base_add_symm ev]; rfl
  have q0:q' 0=0:=by simp only [q',map_zero]; simp [qBase,halfBit]
  have r0:modelQ c 0=0:=(by decide : ∀ c:Bool,modelQ c 0=0) c
  have rear (w:Word 2) (ne:w≠0):D.qBase (J w).val=1:=
    D.kernel_anisotropic hk hd ev ub m _ (J w).property (fun z=>ne (J.map_eq_zero_iff.mp (Subtype.ext z)))
  have front (i:Fin 4):q' (Isotropic.unit 6 (i.castAdd 2))=0 := by
    change D.qBase (D.frameEncode m e J (Isotropic.unit 6 (i.castAdd 2)))=0
    rw [D.frame_image_front m]; exact D.markedAt_q m hk ev ub hr empty _
  have aft (i:Fin 2):q' (Isotropic.unit 6 (Fin.natAdd 4 i))=1 := by
    change D.qBase (D.frameEncode m e J (Isotropic.unit 6 (Fin.natAdd 4 i)))=1
    rw [D.frame_image_rear m]; exact rear _ ((by decide : ∀ i:Fin 2,Isotropic.unit 2 i≠0) i)
  have axes (i:Fin 6):q' (Isotropic.unit 6 i)=modelQ c (Isotropic.unit 6 i) := by
    refine Fin.addCases (m:=4) (n:=2) (fun a=>?_) (fun b=>?_) i
    · rw [front]
      exact (by decide : ∀ c:Bool,∀ a:Fin 4,modelQ c (Isotropic.unit 6 (a.castAdd 2))=0) c a |>.symm
    · rw [aft]
      exact (by decide : ∀ c:Bool,∀ a:Fin 2,modelQ c (Isotropic.unit 6 (Fin.natAdd 4 a))=1) c b |>.symm
  have mix (i:Fin 4) (j:Fin 2):
      q' (Isotropic.unit 6 (i.castAdd 2)+Isotropic.unit 6 (Fin.natAdd 4 j))=1 := by
    rw [qa,front,aft,zero_add]
    change 1+D.quotientPair (D.frameEncode m e J (Isotropic.unit 6 (i.castAdd 2)))
      (D.frameEncode m e J (Isotropic.unit 6 (Fin.natAdd 4 j)))=1
    rw [D.frame_image_front m,D.frame_image_rear m,←D.markedAt_eval m hr]
    have mem:(J (Isotropic.unit 2 j)).val∈(D.siteEval m).ker:=(D.site_kernel m).symm ▸ (J (Isotropic.unit 2 j)).property
    have z: D.siteEval m (J (Isotropic.unit 2 j)).val=0:=mem
    rw [z,Pi.zero_apply,add_zero]
  have pairs (i j:Fin 6) :
      q' (Isotropic.unit 6 i+Isotropic.unit 6 j)=modelQ c (Isotropic.unit 6 i+Isotropic.unit 6 j) := by
    refine Fin.addCases (m:=4) (n:=2) (fun a=>?_) (fun b=>?_) i
    · refine Fin.addCases (m:=4) (n:=2) (fun d=>?_) (fun d=>?_) j
      · rw [qa,front,front,zero_add,zero_add]
        change D.quotientPair (D.frameEncode m e J (Isotropic.unit 6 (a.castAdd 2)))
          (D.frameEncode m e J (Isotropic.unit 6 (d.castAdd 2)))=_
        rw [D.frame_image_front m,D.frame_image_front m,gram]
        exact (by decide : ∀ c:Bool,∀ a d:Fin 4,FiveAbstractGraph.entry (FiveAbstractGraph.candidate (if c then 0 else 1)) a.castSucc d.castSucc =
          modelQ c (Isotropic.unit 6 (a.castAdd 2)+Isotropic.unit 6 (d.castAdd 2))) c a d
      · rw [mix]
        exact ((by decide : ∀ c:Bool,∀ a:Fin 4,∀ d:Fin 2,modelQ c (Isotropic.unit 6 (a.castAdd 2)+
          Isotropic.unit 6 (Fin.natAdd 4 d))=1) c a d).symm
    · refine Fin.addCases (m:=4) (n:=2) (fun d=>?_) (fun d=>?_) j
      · rw [add_comm (Isotropic.unit 6 (Fin.natAdd 4 b)),mix]
        exact ((by decide : ∀ c:Bool,∀ a:Fin 4,∀ d:Fin 2,modelQ c (Isotropic.unit 6 (a.castAdd 2)+
          Isotropic.unit 6 (Fin.natAdd 4 d))=1) c d b).symm
      · change D.qBase (D.frameEncode m e J (Isotropic.unit 6 (Fin.natAdd 4 b)+Isotropic.unit 6 (Fin.natAdd 4 d)))=_
        by_cases eq:b=d
        · subst d
          have tw:Isotropic.unit 6 (Fin.natAdd 4 b)+Isotropic.unit 6 (Fin.natAdd 4 b)=0 :=
            (add_eq_zero_iff_eq _ _).mpr rfl
          rw [tw,map_zero,show D.qBase 0=0 by simp [qBase,halfBit],r0]
        · rw [map_add,D.frame_image_rear m,D.frame_image_rear m]
          change D.qBase ((J (Isotropic.unit 2 b)+J (Isotropic.unit 2 d)).val)=_
          rw [←map_add,rear _ ((by decide : ∀ b d:Fin 2,b≠d→Isotropic.unit 2 b+Isotropic.unit 2 d≠0) b d eq)]
          exact ((by decide : ∀ c:Bool,∀ b d:Fin 2,b≠d→modelQ c (Isotropic.unit 6 (Fin.natAdd 4 b)+
            Isotropic.unit 6 (Fin.natAdd 4 d))=1) c b d eq).symm
  exact congrFun (quadratic_basis_ext q' (modelQ c) P (modelPair c) qa (modelQ_add c) q0 r0 axes pairs)
end Binary57.Chart
