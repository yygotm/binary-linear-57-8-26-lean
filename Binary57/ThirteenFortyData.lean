import Binary57.EvenAuxPrice
import Binary57.ScalarSolve
import Binary57.BinaryScalarIndex
namespace Binary57.LocalPrices.EvenAux
open BinaryBasics CodeArithmetic PairNormal ScalarLinear
open scoped Classical BigOperators
set_option maxRecDepth 8192
set_option maxHeartbeats 1750000

structure Data where
  heights:Fin 64→ℕ
  quadratic:Fin 64→ℕ
  zeroRow:Fin 17→Fin 64
  pivots:Finset (Fin 22)
  red:Fin 22→Word 17
  free:Fin 5↪Fin 22
  hits:Fin 64→Fin 32

def vec5 (x:Fin 32):Word 5:=fun i=>if x.val.testBit i.val then 1 else 0
def x5 (r:Word 5):Fin 32:=⟨idx5 r,by
  have v:∀ r:Word 5,idx5 r<32:=by decide +kernel
  exact v r⟩

theorem vec5_idx : ∀ r:Word 5,vec5 (x5 r)=r:=by decide +kernel

def idxFin (x:Word 6):Fin 64:=⟨idx x,index_lt x⟩
theorem idxFin_pt (x:Fin 64):idxFin (pt x.val)=x:=Fin.ext (index_pt x)

def feat (x:Word 6):Word 22:=fun i=>mono (termSet (coefficients6 i)) x
def Data.rows (D:Data) (i:Fin 17):Word 22:=feat (pt (D.zeroRow i).val)
def Data.height (D:Data) (x:Word 6):ℤ:=D.heights (idxFin x)
def Data.quad (D:Data) (x:Word 6):ℕ:=D.quadratic (idxFin x)

def Data.entry (D:Data) (a:Fin 22) (j:Fin 5):F :=
  if a∈D.pivots then ∑ i,D.red a i*D.rows i (D.free j) else if D.free j=a then 1 else 0

def Data.hitOK (D:Data) (x:Fin 64) (j:Fin 5):Prop:=
    vec5 (D.hits x) j=∑ a:Fin 22,feat (pt x.val) a*D.entry a j
instance (D:Data) (x:Fin 64) (j:Fin 5):Decidable (D.hitOK x j):=by unfold Data.hitOK; infer_instance

def Data.bit (D:Data) (c:Fin 32) (x:Fin 64):ℕ:=ScalarSeven.parity ((D.hits x).val &&& c.val) 5

theorem numeric_bit (u v:Fin 32):
    ScalarSeven.parity (u.val &&& v.val) 5=(dot (vec5 u) (vec5 v)).val :=
  (by decide +kernel : ∀ u v:Fin 32,ScalarSeven.parity (u.val &&& v.val) 5=
    (dot (vec5 u) (vec5 v)).val) u v

set_option maxHeartbeats 4200000 in
theorem span (D:Data)
    (rOK:∀ a∈D.pivots,∀ j∈D.pivots,
      (∑ i,D.red a i*D.rows i j)=(if a=j then 1 else 0))
    (freeOK:Finset.univ.image D.free=Finset.univ \ D.pivots)
    (zero:∀ i:Fin 17,(D.zeroRow i).val≠0 ∧ D.heights (D.zeroRow i)=0)
    (hit:∀ x j,D.hitOK x j)
    (g:Word 6→F) (dg:degreeLE 2 g) (vanish:∀ x,x≠0→D.height x=0→g x=0) :
    ∃ a:Fin 32,∀ x:Fin 64,(g (pt x.val)).val=D.bit a x := by
  obtain ⟨b,r⟩:=coefficient_vector6 g dg
  change ∀ x,g x=dot (feat x) b at r
  have row (i:Fin 17):dot (D.rows i) b=0:=by
    change dot (feat (pt (D.zeroRow i).val)) b=0
    rw [←r]
    apply vanish
    · intro eq
      exact (zero i).1 ((index_pt (D.zeroRow i)).symm.trans
        (congrArg idx eq |>.trans (by decide)))
    · unfold Data.height
      rw [idxFin_pt]
      exact_mod_cast (zero i).2
  obtain ⟨c,eq⟩:=solve D.rows D.pivots D.red rOK D.free freeOK b row
  have be (a:Fin 22):b a=∑ j:Fin 5,D.entry a j*c j:=by
    rw [eq a]
    simp only [Data.entry]
    by_cases h:a∈D.pivots
    · simp only [h,ite_true]
      rw [show ∀ r:F,-r=r by decide]
    · simp only [h,ite_false,ite_mul,one_mul,zero_mul]
  refine ⟨x5 c,fun x=>?_⟩
  have dot_expansion :
      dot (feat (pt x.val)) b=dot (vec5 (D.hits x)) c := by
    unfold dot
    conv_lhs =>
      enter [2, a]
      rw [be a,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [show vec5 (D.hits x) j=∑ a:Fin 22,feat (pt x.val) a*D.entry a j from hit x j,
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun a _=>by ring)
  rw [r,dot_expansion,Data.bit,numeric_bit,vec5_idx]

def baseCost (D:Data) (c:Fin 32):ℕ :=
  (List.ofFn (fun x:Fin 63=>let p:=x.succ; (D.heights p-1)*D.bit c p)).sum

def fixedCost (D:Data) (a b c:Fin 32):ℕ :=
  (List.ofFn (fun x:Fin 63=>let p:=x.succ;
    evalLow (D.heights p) (D.quadratic p) (D.bit a p+D.bit b p+D.bit c p))).sum

def plus5 (a b:Fin 32):Fin 32:=⟨(a.val ^^^ b.val)%32,by omega⟩

theorem plus5_vec : ∀ a b:Fin 32,vec5 (plus5 a b)=vec5 a+vec5 b :=by decide +kernel

theorem bit_add (D:Data) (a b:Fin 32) (x:Fin 64):
    D.bit (plus5 a b) x=(D.bit a x+D.bit b x)%2 := by
  simp only [Data.bit,numeric_bit,plus5_vec,dot_add_right]
  exact (by decide : ∀ a b:F,(a+b).val=(a.val+b.val)%2) _ _

def PricePair (D:Data) (a b:Fin 32):Prop :=
  let c:=plus5 a b
  D.bit a 0=1→D.bit b 0=1→D.bit c 0=0→
  baseCost D a≤27→baseCost D b≤27→baseCost D c≤36→90<fixedCost D a b c

instance (D:Data) (a b:Fin 32):Decidable (PricePair D a b):=by
  dsimp only [PricePair]
  infer_instance


end Binary57.LocalPrices.EvenAux
