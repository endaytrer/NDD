package application.wan.cflobdd.verifier.apkeep.utils;

import org.ants.cflobdd.CFLOBDD;

import application.wan.cflobdd.verifier.common.BDDACLWrapper;

public class PrefixItem {

	public CFLOBDD rule_bdd;
	public CFLOBDD matches;
	public int priority;
	public String outinterface;

	public PrefixItem(int p, String iname) {
		priority = p;
		outinterface = iname;
		rule_bdd = BDDACLWrapper.bddFalse.clone();
		matches = BDDACLWrapper.bddFalse.clone();
	}

	public PrefixItem(int p, String iname, CFLOBDD bdd1) {
		priority = p;
		outinterface = iname;
		rule_bdd = bdd1;
		matches = BDDACLWrapper.bddFalse.clone();
	}

	public PrefixItem(int p, String iname, CFLOBDD bdd1, CFLOBDD bdd2) {
		priority = p;
		outinterface = iname;
		rule_bdd = bdd1;
		matches = bdd2;
	}

	@Override
	public boolean equals(Object o) {
		PrefixItem another = (PrefixItem) o;
		if (priority != another.priority)
			return false;
		if (!outinterface.equals(another.outinterface))
			return false;

		return true;
	}

	public int GetPriority() {
		return priority;
	}

	public String toString() {
		return priority + "; " + outinterface;
	}

	public static void main(String[] args) {
		// TODO Auto-generated method stub
	}

}
