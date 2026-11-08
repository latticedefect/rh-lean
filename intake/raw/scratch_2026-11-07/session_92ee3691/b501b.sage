M3 = BrandtModule(167, 3); M1 = BrandtModule(167, 1)
import inspect
print(inspect.signature(M3.degeneracy_map) if hasattr(inspect,'signature') else '')
print(M3.degeneracy_map.__doc__[:1500])
print("monodromy weights 501:", M3.monodromy_weights())
print("monodromy weights 167:", M1.monodromy_weights())
