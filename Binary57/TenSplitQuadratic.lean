import Binary57.TenCentered
import Binary57.ThirteenTranslatedData
namespace Binary57.TenComplement.Split
open Binary58 BinaryBasics CodeArithmetic Marks Isotropic Chart
open LocalPrices.ThirteenTranslated
open scoped Classical BigOperators
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def component (j:Fin 3) (u:Word 2):Triple:=fun i=>if i=j then u else 0

def read (x:Word 6):Triple:=fun i j=>x ⟨2*i.val+j.val,by omega⟩

def readLinear : Word 6≃ₗ[F] Triple where
  toFun:=read
  invFun x:=![x 0 0,x 0 1,x 1 0,x 1 1,x 2 0,x 2 1]
  left_inv x:=by funext i; fin_cases i <;> rfl
  right_inv x:=by funext i j; fin_cases i <;> fin_cases j <;> rfl
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def pair (k:Word 4) (u v:Word 2):F:=
  k 0*u 0*v 0+k 1*u 0*v 1+k 2*u 1*v 0+k 3*u 1*v 1

def split (p q r:Word 4) (x:Triple):F:=
  pair p (x 0) (x 1)+pair q (x 0) (x 2)+pair r (x 1) (x 2)

def J : Word 4:=![0,1,1,0]
def K : Word 4:=![1,1,0,1]
def Kt : Word 4:=![1,0,1,1]

def det (p:Word 4):F:=p 0*p 3+p 1*p 2
def adjust (p:Word 4) (u:Word 2):Word 2:=
  ![p 3*u 1+p 1*u 0,p 2*u 1+p 0*u 0]

noncomputable def adjustLinear (p:Word 4) (h:det p=1):Word 2≃ₗ[F] Word 2 :=
  LinearEquiv.ofBijective
    { toFun:=adjust p
      map_add':=fun x y=>by funext i; fin_cases i <;> simp [adjust,mul_add] <;> ring
      map_smul':=fun a x=>by funext i; fin_cases i <;> simp [adjust,mul_add] <;> ring }
    ((by decide +kernel : ∀ p:Word 4,det p=1→Function.Bijective (adjust p)) p h)

theorem adjust_pair :
    ∀ (p:Word 4) (x y:Word 2), det p=1→pair p x (adjust p y)=pair J x y :=
  by decide +kernel

theorem coefficient (B:Word 2→ₗ[F] Word 2→ₗ[F] F) :
    ∃ k:Word 4,∀ x y,B x y=pair k x y := by
  let e:=unit 2
  refine ⟨![B (e 0) (e 0),B (e 0) (e 1),B (e 1) (e 0),B (e 1) (e 1)],fun x y=>?_⟩
  have e2:∀ x:Word 2,x=x 0 • unit 2 0+x 1 • unit 2 1:=by decide +kernel
  conv_lhs => rw [e2 x,e2 y]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,pair]
  change _=B (e 0) (e 0)*x 0*y 0+B (e 0) (e 1)*x 0*y 1+
    B (e 1) (e 0)*x 1*y 0+B (e 1) (e 1)*x 1*y 1
  ring

theorem mass_sum (p q r:Word 4) :
    (∑ x:Triple,(split p q r x).val)=36→ det p=1 ∧ det q=1 := by
   
  have row (p q:Word 4) (b c:Word 2) (z:F):
      (∑ a:Word 2,(pair p a b+pair q a c+z).val)=
      if pair p (unit 2 0) b=pair q (unit 2 0) c ∧ pair p (unit 2 1) b=pair q (unit 2 1) c
      then 4*z.val else 2 := (by decide +kernel : ∀ (p q:Word 4) (b c:Word 2) (z:F),
      (∑ a:Word 2,(pair p a b+pair q a c+z).val)=
      if pair p (unit 2 0) b=pair q (unit 2 0) c ∧ pair p (unit 2 1) b=pair q (unit 2 1) c
      then 4*z.val else 2) p q b c z
  have e : (∑ x:Triple,(split p q r x).val)=
      ∑ b:Word 2,∑ c:Word 2,∑ a:Word 2,(pair p a b+pair q a c+pair r b c).val := by
    let k : Triple ≃ Word 2 × Word 2 × Word 2 :=
      { toFun:=fun x=>(x 1,x 2,x 0)
        invFun:=fun x=>![x.2.2,x.1,x.2.1]
        left_inv:=by intro x; funext i; fin_cases i <;> rfl
        right_inv:=by rintro ⟨a,b,c⟩; rfl }
    calc
      _=∑ y:Word 2 × Word 2 × Word 2,(pair p y.2.2 y.1+pair q y.2.2 y.2.1+pair r y.1 y.2.1).val :=
        Fintype.sum_equiv k _ _ (fun _=>rfl)
      _=_ := by simp only [Fintype.sum_prod_type]
  rw [e]
  simp only [row]
  exact (by decide +kernel : ∀ p q r:Word 4,
    ((∑ b:Word 2,∑ c:Word 2,
      if pair p (unit 2 0) b=pair q (unit 2 0) c ∧ pair p (unit 2 1) b=pair q (unit 2 1) c
      then 4*(pair r b c).val else 2))=36 → det p=1 ∧ det q=1) p q r

theorem mass_last : ∀ r:Word 4,(∑ x:Triple,(split J J r x).val) = 36 → r=K ∨ r=Kt :=
  by decide +kernel

theorem swap_last : ∀ x:Triple,split J J Kt ![x 0,x 2,x 1]=split J J K x:=by decide +kernel

theorem walsh_model : ∀ z:Word 6,
    (∑ x:Word 6,sign (split J J K (read x)+(countBlocks (read x):F))*sign (dot z x))=
    if z∈pointsA then 8 else -8 := by decide +kernel

theorem support_model : ∀ z:Word 6,
    (z∈pointsE ↔ z=0 ∨ ∃ (i:Fin 3) (v:Word 2),v≠0∧
      ∀ x:Word 6,dot z x=dot v (read x i)) := by decide +kernel

end Binary57.TenComplement.Split
