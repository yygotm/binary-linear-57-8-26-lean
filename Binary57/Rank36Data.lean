import Binary57.FastScalar
import Binary57.BinaryScalarIndex
namespace Binary57.LocalPrices
open BinaryBasics CodeArithmetic PairNormal
open scoped Classical BigOperators
set_option maxRecDepth 16384

 
structure ScalarRecord where
  denom : ℤ
  slopes : List (ℕ×ℤ)
  prices : Array ℤ
  deriving Inhabited

def ScalarRecord.table (r:ScalarRecord) : Table 63 r.slopes.length :=
  ⟨r.denom,fun p=>(r.slopes.get p).2,fun i=>r.prices[i.val]!⟩
def ScalarRecord.freq (r:ScalarRecord) (p:Fin r.slopes.length) : Fin 64 :=
  ⟨(r.slopes.get p).1%64,Nat.mod_lt _ (by decide)⟩
def ScalarRecord.char (r:ScalarRecord) (p:Fin r.slopes.length) (i:Fin 63):ℤ:=
  charSign (r.freq p).val i

def rankHeight (h x:ℕ):ℕ :=
  if h=5 then
    #[0,8,3,2,3,2,1,2,3,2,1,2,1,2,1,0,3,0,3,2,3,2,1,2,3,2,1,2,1,2,1,0,3,0,3,2,3,2,1,2,3,2,1,2,1,2,1,0,1,2,1,0,1,0,3,0,1,0,3,0,3,0,3,2][x]!
  else #[0,8,2,2,2,2,0,2,3,3,1,3,1,3,1,1,2,0,2,2,2,2,0,2,3,3,1,3,1,3,1,1,2,0,2,2,2,2,0,2,3,3,1,3,1,3,1,1,0,2,0,0,0,0,2,0,1,1,3,1,3,1,3,3][x]!

def rankAxis (h:ℕ):Fin 6:=if h=5 then 0 else 3
def rankBase (h:ℕ):F:=if h=5 then 1 else 0
def drop36 (h x:ℕ):ℕ:=if h=5 then x/2 else x%8+8*(x/16)
def onEven (h x:ℕ):Bool:=if h=5 then x.testBit 0 else !(x.testBit 3)
def originParity (h n:ℕ):ℕ:=((n-2*h)/4)%2
def rankParity (h n b x:ℕ):ℕ:=
  if onEven h x then ScalarSeven.quadBit b (drop36 h x)
  else ScalarSeven.highBit b (drop36 h x) ^^^ (if h=5 then originParity h n else 0)
def rankRows (h n b:ℕ) (i:Fin 63):ScalarRow :=
  ⟨rankHeight h (i.val+1),rankParity h n b (i.val+1),if i.val=0 then 3 else 0,true⟩
def originOK (h n b:ℕ):Prop := h=6 → b%2=originParity h n
instance (h n b:ℕ):Decidable (originOK h n b) := by unfold originOK; infer_instance
def rankSlice (h:ℕ): (Word 5×F)≃ₗ[F] Word 6:=slice (rankAxis h)
def rankActualParity (h n b:ℕ) (i:Fin 63) : ℕ :=
  let p:=(rankSlice h).symm (point i)
  let c:=mask16 b
  (if p.2=rankBase h then poly c p.1 else
    high c p.1+(if h=5 then (originParity h n:F) else 0)).val

def parityCheck (h n b:ℕ):Bool :=
  (List.finRange 63).all (fun i=> rankActualParity h n b i == (rankRows h n b i).parity)
theorem parity_check_sound {h n b:ℕ} (ok:parityCheck h n b=true) (i:Fin 63):
    rankActualParity h n b i=(rankRows h n b i).parity :=
  beq_iff_eq.mp (List.all_eq_true.mp ok i (List.mem_finRange i))
end Binary57.LocalPrices
