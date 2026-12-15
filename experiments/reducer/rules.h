// Candidate names select equations to check. A fresh kernel checker must
// validate them for this environment before any compiled rule may fire.
inline thread_local bool checking_equations = false;

enum class Fast { None, All, Any, And, Or, Decide, Vector, Count };

struct Equations {
    expr truth = mk_constant(name{"Bool", "true"});
    expr falsity = mk_constant(name{"Bool", "false"});
    expr conjunction = mk_constant(name{"Bool", "and"});
    expr disjunction = mk_constant(name{"Bool", "or"});
    expr decide = mk_constant(name{"Decidable", "decide"});
    expr yes = mk_constant(name{"Decidable", "isTrue"});
    expr no = mk_constant(name{"Decidable", "isFalse"});
    levels zero = levels(mk_level_zero());
    expr all = mk_constant(name{"List", "all"}, zero);
    expr any = mk_constant(name{"List", "any"}, zero);
    expr nil = mk_constant(name{"List", "nil"}, zero);
    expr cons = mk_constant(name{"List", "cons"}, zero);
    expr vec = mk_constant(name{"Matrix", "vecCons"}, zero);
    expr fin = mk_constant(name{"Fin", "mk"});
    expr smaller = mk_constant(name{"Nat", "lt_of_succ_lt_succ"});
    // Slot order is n, predecessor, proof of the successor bound.
    expr predecessor = mk_app(fin, mk_bvar(0), mk_bvar(1),
                              mk_app(smaller, mk_bvar(1), mk_bvar(0), mk_bvar(2)));

    Fast classify(expr const &e) const {
        if (e == all) return Fast::All;
        if (e == any) return Fast::Any;
        if (e == conjunction) return Fast::And;
        if (e == disjunction) return Fast::Or;
        if (e == decide) return Fast::Decide;
        if (e == vec) return Fast::Vector;
        return Fast::None;
    }

    bool verified[static_cast<unsigned>(Fast::Count)]{};

    void verify(environment const &env, Fast op) {
        bool &done = verified[static_cast<unsigned>(op)];
        if (done)
            return;
        if (op == Fast::All)
            verify(env, Fast::And);
        if (op == Fast::Any)
            verify(env, Fast::Or);

        flet<bool> guard(checking_equations, true);
        try {
            verify_core(env, op);
        } catch (kernel_exception const &) {
            throw Unsupported{"equation environment"};
        }
        done = true;
    }

  private:
    // Both sides are closed over the same arbitrary inputs. Check the
    // declared operation type, then both terms, their types and conversion.
    void verify_core(environment const &env, Fast op) const {
        type_checker tc(env);
        local_ctx ctx;
        name_generator gen;
        auto local = [&](expr const &type) {
            return ctx.mk_local_decl(gen, name("v"), type);
        };
        auto signature = [&](expr value, expr expected) {
            tc.check(expected, names());
            require(tc.is_def_eq(tc.check(value, names()), expected), "rule signature");
        };
        auto equation = [&](std::initializer_list<expr> vars, expr lhs, expr rhs) {
            expr left = ctx.mk_lambda(vars, lhs);
            expr right = ctx.mk_lambda(vars, rhs);
            auto t = tc.check(left, names());
            auto s = tc.check(right, names());
            require(tc.is_def_eq(t, s) && tc.is_def_eq(left, right), "equation");
        };
        auto ctor = [&](expr const &head, name const &induct, unsigned params, unsigned fields) {
            auto info = env.get(const_name(head));
            require(info.is_constructor(), "rule constructor");
            auto const &c = info.to_constructor_val();
            require(c.get_induct() == induct && c.get_nparams() == params &&
                    c.get_nfields() == fields, "rule layout");
        };

        auto type = mk_sort(mk_level_one());
        auto alpha = local(type);
        if (op == Fast::Vector) {
            auto nat = mk_constant(name("Nat"));
            auto succ = mk_constant(name{"Nat", "succ"});
            auto lt = mk_constant(name{"Nat", "lt"});
            auto fin_type = mk_constant(name("Fin"));
            auto n = local(nat);
            auto x = local(alpha);
            auto tail = local(mk_pi(name("i"), mk_app(fin_type, n), alpha));
            auto bound = mk_app(succ, n);
            auto index = local(mk_app(fin_type, bound));
            auto j = local(nat);
            auto hj = local(mk_app(lt, j, n));
            ctor(fin, name("Fin"), 1, 2);
            signature(vec, ctx.mk_pi({alpha, n, x, tail, index}, alpha));
            signature(fin, ctx.mk_pi({n, j, hj}, mk_app(fin_type, n)));

            auto v = mk_app(vec, alpha, n, x, tail);
            auto z = mk_constant(name{"Nat", "zero"});
            auto hz = local(mk_app(lt, z, bound));
            equation({alpha, n, x, tail, hz}, mk_app(v, mk_app(fin, bound, z, hz)), x);

            auto selected = mk_app(succ, j);
            auto h = local(mk_app(lt, selected, bound));
            expr vars[] = {n, j, h};
            equation({alpha, n, x, tail, j, h},
                     mk_app(v, mk_app(fin, bound, selected, h)),
                     mk_app(tail, instantiate(predecessor, 3, vars)));
            return;
        }

        auto boolean = mk_constant(name("Bool"));
        signature(boolean, type);
        ctor(truth, name("Bool"), 0, 0);
        ctor(falsity, name("Bool"), 0, 0);
        if (op == Fast::And || op == Fast::Or) {
            auto a = local(boolean);
            auto b = local(boolean);
            auto select = op == Fast::And ? conjunction : disjunction;
            signature(select, ctx.mk_pi({a, b}, boolean));
            equation({b}, mk_app(select, truth, b), op == Fast::And ? b : truth);
            equation({b}, mk_app(select, falsity, b), op == Fast::And ? falsity : b);
            return;
        }

        if (op == Fast::Decide) {
            auto prop = local(mk_sort(mk_level_zero()));
            auto dec = mk_app(mk_constant(name("Decidable")), prop);
            auto instance = local(dec);
            auto h = local(prop);
            auto nh = local(mk_app(mk_constant(name("Not")), prop));
            ctor(yes, name("Decidable"), 1, 1);
            ctor(no, name("Decidable"), 1, 1);
            signature(decide, ctx.mk_pi({prop, instance}, boolean));
            signature(yes, ctx.mk_pi({prop, h}, dec));
            signature(no, ctx.mk_pi({prop, nh}, dec));
            equation({prop, h}, mk_app(decide, prop, mk_app(yes, prop, h)), truth);
            equation({prop, nh}, mk_app(decide, prop, mk_app(no, prop, nh)), falsity);
            return;
        }

        require(op == Fast::All || op == Fast::Any, "unknown rule");
        auto x = local(alpha);
        auto list = mk_app(mk_constant(name("List"), zero), alpha);
        auto xs = local(list);
        auto p = local(mk_pi(name("x"), alpha, boolean));
        auto fold = op == Fast::All ? all : any;
        auto select = op == Fast::All ? conjunction : disjunction;
        auto empty = op == Fast::All ? truth : falsity;
        ctor(nil, name("List"), 1, 0);
        ctor(cons, name("List"), 1, 2);
        signature(nil, ctx.mk_pi({alpha}, list));
        signature(cons, ctx.mk_pi({alpha, x, xs}, list));
        signature(fold, ctx.mk_pi({alpha, xs, p}, boolean));
        auto tail = mk_app(fold, alpha, xs, p);
        auto items = mk_app(cons, alpha, x, xs);
        equation({alpha, p}, mk_app(fold, alpha, mk_app(nil, alpha), p), empty);
        equation({alpha, x, xs, p}, mk_app(fold, alpha, items, p),
                 mk_app(select, mk_app(p, x), tail));
    }
};
