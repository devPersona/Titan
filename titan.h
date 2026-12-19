#include <functional>
#include <iostream>
#include <utility>

#define TTN_GET(i, tup) \
	ttn::get<i>(tup)
#define TTN_WRAPPER(arg, name, ret) \
	[&](auto&& name) -> decltype(auto) { return ret; }(arg)
#define TTN_ARGS1(t) 		   	   TTN_GET(0, t)
#define TTN_ARGS2(t) TTN_ARGS1(t), TTN_GET(1, t)
#define TTN_ARGS3(t) TTN_ARGS2(t), TTN_GET(2, t)
#define TTN_ARGS4(t) TTN_ARGS3(t), TTN_GET(3, t)
#define TTN_ARGS5(t) TTN_ARGS4(t), TTN_GET(4, t)
#define TTN_ARGS6(t) TTN_ARGS5(t), TTN_GET(5, t)
#define TTN_APPLY(n, func, tup) TTN_WRAPPER(tup, _ttn_t, func(TTN_ARGS##n(_ttn_t)))

namespace ttn {

	template<typename ...T>
	struct tuple;

	template<typename T> using lambda = std::function<T>;
	template<typename T> using ptr    = T*;
						 using string = std::string;

	template<typename T> [[noreturn]] T never() { __builtin_unreachable(); }



	string stringOf(int    		  v) { return std::to_string(v);    }
	string stringOf(long		  v) { return std::to_string(v);    }
	string stringOf(bool   		  v) { return v ? "true" : "false"; }
	string stringOf(const string& v) { return v; 				    }
	string stringOf(const char*   v) { return v; 				    } 
	string stringOf(float  	      v) {
		string str = std::to_string(v);
		str.erase(str.find_last_not_of('0') + 1);
		if (str.back() == '.') str.pop_back();
		return str;
	}
	template <typename T> string stringOf(const T* p) {
		static constexpr char hex[] = "0123456789abcdef";
		return "(null)";
	}
	template<typename ...T> string stringOf     (const tuple<T...>& t) { return string("(") + stringOfTuple(t); }
	template<typename ...T> string stringOfTuple(const tuple<T...>& t) { return stringOf(t.v) + ", " + stringOfTuple(t.rest); }
	template<typename    T> string stringOfTuple(const tuple<T>&    t) { return stringOf(t.v) +  ")"; }


	template<typename T> void trace(T item) { std::cout << stringOf(item) << "\n"; }

	template<typename T>
	struct tuple<T> {
		static constexpr size_t len = 1;
	
		T v;

		string toString() const { return stringOf(*this); }

	};

	template<typename T, typename ...Rest>
	struct tuple<T, Rest...> {
		static constexpr size_t len = tuple<Rest...>::len + 1;

		T v;
		tuple<Rest...> rest;

		string toString() const { return stringOf(*this); }

	};


	template<size_t N, typename T, typename ...Rest> const    T& get(const tuple<T, Rest...>& t) requires(N == 0)       		                    { return t.v; 			     }
	template<size_t N, typename T, typename ...Rest> 	      T& get(	   tuple<T, Rest...>& t) requires(N == 0)       		                    { return t.v; 			     }
	template<size_t N, typename T, typename ...Rest> const auto& get(const tuple<T, Rest...>& t) requires(N <= tuple<T, Rest...>::len - 1 && N > 0) { return get<N - 1>(t.rest); }
	template<size_t N, typename T, typename ...Rest> 	   auto& get(	   tuple<T, Rest...>& t) requires(N <= tuple<T, Rest...>::len - 1 && N > 0) { return get<N - 1>(t.rest); }

	template<typename F, typename T, size_t ...Seq>
	decltype(auto) apply_each(F&& f, T&& args, std::index_sequence<Seq...>) {
		return f(get<Seq>(args)...);
	}
	template<typename F, typename T>
	decltype(auto) apply(F&& f, T&& args) {
		auto seq = std::make_index_sequence<std::remove_reference_t<T>::len>{};
		return apply_each(std::forward<F>(f), std::forward<T>(args), seq);
	}
}