import IndexCore
import PaintedNumeric
namespace PaintedCube.LocalConfigurations

def fromArithmetic (o : PaintedCube.Octant) : Features := ⟨o.x,o.y,o.z,o.short,o.hand⟩

theorem arithmetic_table : geometryRows.map features = octants.map fromArithmetic := by
  rw [feature_correspondence,allO_eq]
  decide +kernel

def rowIndex : Fin 378 ≃ Fin octants.length := finCongr octants_length.symm

theorem arithmetic_row (i : Fin 378) :
    features (localRow i) = fromArithmetic (octants.get (rowIndex i)) := by
  have h := (List.ext_getElem_iff.mp arithmetic_table).2 i.val
    (by simpa only [List.length_map,rows_length] using i.isLt)
    (by simpa only [List.length_map,octants_length] using i.isLt)
  simpa [localRow, rowIndex, List.get_eq_getElem] using h

end PaintedCube.LocalConfigurations
