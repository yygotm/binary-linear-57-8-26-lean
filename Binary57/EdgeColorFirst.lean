import Binary57.EdgeColorModel
namespace Binary57.EdgeColor
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
def idx (i:Nat) (j:Fin 8):Fin 64:=⟨(8*i+j.val)%64,Nat.mod_lt _ (by decide)⟩
def block (i:Nat):Prop:=∀ j:Fin 8,Check (idx i j)
instance (i:Nat):Decidable (block i):=inferInstanceAs (Decidable (∀ j:Fin 8,Check (idx i j)))
def unpack (i:Fin 64):State:=(fun j=>if i.val.testBit j.val then 1 else 0,fun j=>if i.val.testBit (4+j.val) then 1 else 0)
theorem unpack_id:∀ x:State,unpack (id x)=x:=by decide +kernel
def models (i:Nat):Prop:=∀ j:Fin 8,∀ k:Fin 64,
    orthBit (idx i j) k=decide (bil (unpack (idx i j)) (unpack k)=1)
instance (i:Nat):Decidable (models i):=inferInstanceAs (Decidable (∀ j:Fin 8,∀ k:Fin 64,orthBit (idx i j) k=decide (bil (unpack (idx i j)) (unpack k)=1)))
theorem block_zero:block 0:=by decide +kernel
theorem model_zero:models 0:=by decide +kernel
end Binary57.EdgeColor
