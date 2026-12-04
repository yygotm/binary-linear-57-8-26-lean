import Binary57.SixSingCoordinates

namespace Binary57.Chart.SixSingRankFive
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2800000

def sixBits (a:ℕ):Word 6:=fun i=>if a.testBit i.val then 1 else 0

 


def liftColumns (big swapSides:Bool):Fin 6→ℕ:=
  if swapSides then ![17,12,4,6,16,if big then 42 else 58] else ![1,2,20,24,16,49]

def liftMap (big swapSides:Bool):Word 6→ₗ[F] Word 6 where
  toFun x:=∑ i:Fin 6,x i • sixBits (liftColumns big swapSides i)
  map_add' a b:=by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' a x:=by
    simp only [Pi.smul_apply,smul_eq_mul,mul_smul,Finset.smul_sum]
    rfl

theorem lift_involution :
    ∀ a b:Bool,∀ x:Word 6,liftMap a b (liftMap a b x)=x:=by decide +kernel

def liftEquiv (big swapSides:Bool):Word 6≃ₗ[F] Word 6:=
  LinearEquiv.ofLinear (liftMap big swapSides) (liftMap big swapSides)
    (LinearMap.ext (lift_involution big swapSides))
    (LinearMap.ext (lift_involution big swapSides))

theorem lift_fixed :
    ∀ a b:Bool,∀ x:Word 6,canonicalForm a (liftMap a b x)=canonicalForm a x ∧
      wt (canonicalEval (liftMap a b x))=wt (canonicalEval x):=by decide +kernel

def orbitMap (big:Bool) (p:Fin 4):Word 6≃ₗ[F] Word 6:=
  ![LinearEquiv.refl F (Word 6),liftEquiv big false,liftEquiv big true,
    (liftEquiv big false).trans (liftEquiv big true)] p

theorem orbit_props (big:Bool) (i:Fin 4) (x:Word 6):
    canonicalForm big (orbitMap big i x)=canonicalForm big x ∧
      wt (canonicalEval (orbitMap big i x))=wt (canonicalEval x):=by
  fin_cases i
  · exact ⟨rfl,rfl⟩
  · exact lift_fixed big false x
  · exact lift_fixed big true x
  · exact ⟨(lift_fixed big true _).1.trans (lift_fixed big false _).1,
      (lift_fixed big true _).2.trans (lift_fixed big false _).2⟩

def rootRepInt (h:Fin 3) (i:Fin 6):ℕ:=
  if h=0 then ![15,5,62,56,0,0] i
  else if h=1 then ![16,4,2,18,32,54] i
  else ![15,11,13,29,62,56] i

def rootRep (h:Fin 3) (i:Fin 6):Word 6:=sixBits (rootRepInt h i)

theorem single_root_orbit :
    ∀ h:Fin 3,∀ s:Word 6,s≠0→canonicalForm (h==2) s=0→
      (canonicalHigh s↔h≠1)→
      ∃ i:Fin 6,∃ j:Fin 4,(h=0→i.val<4)∧orbitMap (h==2) j (rootRep h i)=s:=by decide +kernel

theorem root_models {C:BinaryCode 57} (D:Chart C 6 2) (h:Fin 3)
    (E:Word 6≃ₗ[F] Word 6) (s:Word 6) (z:s≠0) (q:canonicalForm (h==2) s=0)
    (high:canonicalHigh s↔h≠1)
    (f:∀ x,D.qBase (E x)=canonicalForm (h==2) x)
    (m:∀ x,D.planeMarkMass (E x)=if x∈canonicalZ h s then 1 else 0):
    ∃ i:Fin 6,(h=0→i.val<4) ∧ ∃ J:Word 6≃ₗ[F] Word 6,
        (∀ x,D.qBase (J x)=canonicalForm (h==2) x) ∧
        ∀ x,D.planeMarkMass (J x)=if x∈canonicalZ h (rootRep h i) then 1 else 0:=by
  obtain ⟨i,j,b,js⟩:=single_root_orbit h s z q high
  let A:=orbitMap (h==2) j
  have claims:=orbit_props (h==2) j
  refine ⟨i,b,A.trans E,fun x=>(f (A x)).trans (claims x).1,fun x=>?_⟩
  change D.planeMarkMass (E (A x))=_
  rw [m]
  apply if_congr _ rfl rfl
  have e : A x=s↔x=rootRep h i:=by
    rw [←js]
    exact A.injective.eq_iff
  have mem (s x:Word 6):x∈canonicalZ h s↔(canonicalY (h==2) x∧x≠s)∨h=1∧x=s:=by
    exact ⟨fun m=>(Finset.mem_filter.mp m).2,fun m=>Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩⟩
  rw [mem,mem]
  have y:canonicalY (h==2) (A x)↔canonicalY (h==2) x:=by
    change (canonicalForm (h==2) (A x)=0∧4≤wt (canonicalEval (A x)))↔_
    rw [show canonicalForm (h==2) (A x)=canonicalForm (h==2) x from (claims x).1,
      show wt (canonicalEval (A x))=wt (canonicalEval x) from (claims x).2]
    rfl
  exact or_congr (and_congr y (not_congr e)) (and_congr Iff.rfl e)

end Binary57.Chart.SixSingRankFive
