import Binary57.TightPackets
namespace Binary57.EdgeColor
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
def tightBlock (i:Nat):Prop:=∀ j:Fin 8,TightRow (idx i j)
instance (i:Nat):Decidable (tightBlock i):=inferInstanceAs (Decidable (∀ j:Fin 8,TightRow (idx i j)))
private theorem row0:tightBlock 0:=by decide +kernel
private theorem row1:tightBlock 1:=by decide +kernel
private theorem row2:tightBlock 2:=by decide +kernel
private theorem row3:tightBlock 3:=by decide +kernel
private theorem row4:tightBlock 4:=by decide +kernel
private theorem row5:tightBlock 5:=by decide +kernel
private theorem row6:tightBlock 6:=by decide +kernel
private theorem row7:tightBlock 7:=by decide +kernel
theorem tight_complete (h:Point):TightRow h:=by
  have sm:h.val/8≤7:=by omega
  have a:tightBlock (h.val/8):=by interval_cases h.val/8 <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7
  let j:Fin 8:=⟨h.val%8,Nat.mod_lt _ (by decide)⟩
  have eq:idx (h.val/8) j=h:=by apply Fin.ext; unfold idx; dsimp [j]; omega
  exact eq ▸ a j
end Binary57.EdgeColor
