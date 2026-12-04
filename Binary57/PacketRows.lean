import Binary57.CutPackets
namespace Binary57.EdgeColor
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
def packetBlock (i:Nat):Prop:=∀ j:Fin 8,PacketRow (idx i j)
instance (i:Nat):Decidable (packetBlock i):=inferInstanceAs (Decidable (∀ j:Fin 8,PacketRow (idx i j)))
private theorem row0:packetBlock 0:=by decide +kernel
private theorem row1:packetBlock 1:=by decide +kernel
private theorem row2:packetBlock 2:=by decide +kernel
private theorem row3:packetBlock 3:=by decide +kernel
private theorem row4:packetBlock 4:=by decide +kernel
private theorem row5:packetBlock 5:=by decide +kernel
private theorem row6:packetBlock 6:=by decide +kernel
private theorem row7:packetBlock 7:=by decide +kernel
theorem packet_complete (h:Point):PacketRow h:=by
  have sm:h.val/8≤7:=by omega
  have a:packetBlock (h.val/8):=by interval_cases h.val/8 <;> first | exact row0 | exact row1 | exact row2 | exact row3 | exact row4 | exact row5 | exact row6 | exact row7
  let j:Fin 8:=⟨h.val%8,Nat.mod_lt _ (by decide)⟩
  have eq:idx (h.val/8) j=h:=by apply Fin.ext; unfold idx; dsimp [j]; omega
  exact eq ▸ a j
end Binary57.EdgeColor
