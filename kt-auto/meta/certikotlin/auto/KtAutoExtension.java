package certikotlin.auto;

import org.arend.ext.ArendExtension;
import org.arend.ext.DefinitionContributor;
import org.arend.ext.concrete.ConcreteFactory;
import org.arend.ext.concrete.definition.ConcreteMetaDefinition;
import org.arend.ext.module.LongName;
import org.arend.ext.module.ModulePath;
import org.arend.ext.reference.ArendRef;
import org.arend.ext.reference.MetaRef;
import org.arend.ext.reference.Precedence;
import org.arend.ext.typechecking.DeferredMetaDefinition;
import org.arend.ext.typechecking.ExpressionTypechecker;
import org.arend.ext.typechecking.MetaDefinition;
import org.arend.ext.typechecking.meta.DependencyMetaTypechecker;
import org.arend.ext.typechecking.meta.MetaTypechecker;
import org.jetbrains.annotations.NotNull;
import org.jetbrains.annotations.Nullable;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import static org.arend.ext.prettyprinting.doc.DocFactory.text;

/** Declares the module `Kt.Auto`, which has the tactics `kt-linarith` and `kt-auto`. */
public class KtAutoExtension implements ArendExtension {
  private ConcreteFactory factory;

  @Override
  public void setConcreteFactory(@NotNull ConcreteFactory factory) {
    this.factory = factory;
  }

  @Override
  public void declareDefinitions(@NotNull DefinitionContributor contributor) {
    ModulePath module = ModulePath.fromString("Kt.Auto");
    List<LongName> names = new ArrayList<>();
    Names.DEFINITIONS.forEach((from, definitions) -> {
      contributor.declare(module, ModulePath.fromString(from), java.util.stream.Stream.concat(from.equals("Kt.Base") ? java.util.stream.Stream.of("Maybe") : java.util.stream.Stream.empty(), definitions.stream().filter(n -> !n.contains("."))).toArray(String[]::new));
      for (String name : definitions) names.add(LongName.fromString(name));
    });
    contributor.declare(text("Proves comparisons and equations of Nat, Int32 and non-negative Int by linear arithmetic, from the hypotheses. " +
      "It knows what iadd, isub, imul, imax, ilt, toZ, ... compute where they do not wrap around, and proves that they do not. " +
      "`kt-linarith (e_1, ..., e_n)` also uses the facts e_i."), meta(module, "kt-linarith", names, false));
    contributor.declare(text("Proves routine goals: introduces parameters, takes \\Sigma, and, or apart, uses hypotheses (quantified ones at the indices that occur), " +
      "splits cases, and does what kt-linarith does. `kt-auto (e_1, ..., e_n)` also uses the facts and lemmas e_i."), meta(module, "kt-auto", names, true));
  }

  private ConcreteMetaDefinition meta(ModulePath module, String name, List<LongName> names, boolean auto) {
    MetaRef ref = factory.metaRef(factory.moduleRef(module), name, Precedence.DEFAULT, null, null, null, new MetaTypechecker() {
      @Override
      public @Nullable MetaDefinition typecheck(@NotNull ExpressionTypechecker typechecker, @NotNull ConcreteMetaDefinition definition) {
        List<ArendRef> refs = DependencyMetaTypechecker.extractReferences(definition, names.size(), typechecker.getErrorReporter());
        if (refs == null) return null;
        Map<String, ArendRef> map = new HashMap<>();
        for (int i = 0; i < refs.size(); i++) map.put(names.get(i).toString(), refs.get(i));
        return new DeferredMetaDefinition(new KtAutoMeta(map, auto, 5, List.of()), true);
      }
    });
    return factory.metaDef(ref, Collections.emptyList(), DependencyMetaTypechecker.makeReferences(factory, names));
  }
}
