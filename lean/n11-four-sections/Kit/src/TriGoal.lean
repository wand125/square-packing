import TriSpec
import GeoFinish

namespace S11.Tri
open S11.Trial

def Resolved (F : Property) : Prop :=
  ∀ x t, Admitted F x t → ∀ i, active 2 i → Trial.Init.Goal i (x i)

end S11.Tri
