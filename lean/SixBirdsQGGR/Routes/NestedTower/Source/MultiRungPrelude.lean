import SixBirdsQGGR.Routes.NestedTower.Source.ProductBound

noncomputable section
namespace SixBirdsQGGR.Imported.RealTower
def addKernel (K L : Kernel α β) : Kernel α β := fun a b => K a b + L a b
end SixBirdsQGGR.Imported.RealTower
