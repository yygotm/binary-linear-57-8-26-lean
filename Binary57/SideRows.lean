import Binary57.ModelSides
namespace Binary57.EdgeColor
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
def sideBlock (i:Nat):Prop:=∀ j:Fin 8,SideRow (idx i j)
instance (i:Nat):Decidable (sideBlock i):=inferInstanceAs (Decidable (∀ j:Fin 8,SideRow (idx i j)))
private theorem row0:sideBlock 0:=by decide +kernel
private theorem row1:sideBlock 1:=by decide +kernel
private theorem row2:sideBlock 2:=by decide +kernel
private theorem row3:sideBlock 3:=by decide +kernel
private theorem row4:sideBlock 4:=by decide +kernel
private theorem row5:sideBlock 5:=by decide +kernel
private theorem row6:sideBlock 6:=by decide +kernel
private theorem row7:sideBlock 7:=by decide +kernel
theorem side_complete (h:Point):SideRow h:=by
  have sm:h.val/8≤7:=by omega
  have a:sideBlock (h.val/8):=by interval_cases h.val/8 <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7
  let j:Fin 8:=⟨h.val%8,Nat.mod_lt _ (by decide)⟩
  have eq:idx (h.val/8) j=h:=by apply Fin.ext; unfold idx; dsimp [j]; omega
  exact eq ▸ a j
end Binary57.EdgeColor
