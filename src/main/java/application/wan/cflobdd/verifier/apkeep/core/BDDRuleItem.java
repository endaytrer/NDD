package application.wan.cflobdd.verifier.apkeep.core;

import org.ants.cflobdd.CFLOBDD;

import application.wan.cflobdd.verifier.common.BDDACLWrapper;

public class BDDRuleItem<T> {
	public T rule; // the OpenFlow rule
	public CFLOBDD rule_bdd; // the BDD encoding of rule
	public CFLOBDD matches; // the matched packets

	public BDDRuleItem() {
		rule = null;
		rule_bdd = BDDACLWrapper.bddFalse.clone();
		matches = BDDACLWrapper.bddFalse.clone();
	}

	public BDDRuleItem(T r, CFLOBDD bdd) {
		rule = r;
		rule_bdd = bdd;
		matches = BDDACLWrapper.bddFalse.clone();
	}

	public BDDRuleItem(T r, CFLOBDD bdd, CFLOBDD m) {
		rule = r;
		rule_bdd = bdd;
		matches = m;
	}

	public T GetRule() {
		return rule;
	}
}
